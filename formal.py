"""Source inventory, Lean elaboration, exact axiom reports and kernel replay."""

import os
from pathlib import Path
import re
import subprocess
from dependencies import require, check_dependencies

TOTAL_MODULES = 46
TOTAL_REPORTS = 436
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|axiom|admit|native_decide|implemented_by|unsafe|ofReduceBool|ofReduceNat|proof_wanted|opaque|run_tac|set_option\s+debug)\b"
)
AX = r"(?:propext|Classical[.]choice|Quot[.]sound)"
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \["
    + AX
    + r"(?:, "
    + AX
    + r")*\])$"
)
LOCATION = re.compile(r"^info: ([^\n:]+[.]lean):(\d+):\d+: (.+)$")
ROOTS = ['PhaseSix.product_cardinality', 'PhaseSix.product_density', 'PhaseSix.min_lattice_covolume', 'PhaseSix.max_lattice_density', 'PhaseSix.six_frame', 'PhaseSix.framed_maximum']
EXPECTED = ['Remove', 'Balance', 'Drop', 'SixGrid', 'SignedDigit', 'GramSix', 'Expansion', 'OrbitSix', 'ProductBase', 'FrameData', 'VectorSix', 'WeightSix', 'EncodeSix', 'SharpGrid', 'BallWindow', 'CountMotif', 'VolumeCover', 'VolumeMotif', 'PeriodSix', 'LiftSix', 'PeriodicSix', 'GridClass', 'AllSix', 'WordCRT', 'ProjectCRT', 'SplitColumn', 'SplitGram', 'CostProduct', 'ScanProduct', 'GroupCRT', 'LiftGroup', 'CodeGroup', 'CellVolume', 'SizeCases', 'TableP0T11', 'TableP1T10', 'TableP3T9', 'TableP5T8', 'TableP6T7', 'TableP8T6', 'TableP9T5', 'TableP11T4', 'TableP12T0', 'ProductMaximum', 'SixFrame', 'IntegralMaximum']


def inventory(root):
    source = root
    modules, expected = set(), {}
    for f in sorted(source.rglob("*.lean")):
        rel = f.name
        m = ".".join(f.relative_to(source).with_suffix("").parts)
        require(m not in modules and re.fullmatch(r"\w+", m), "Module path " + rel)
        modules.add(m)
        text = f.read_text()
        require(not FORBIDDEN.search(text), "Prohibited declaration or tactic in " + rel)
        namespaces = re.findall(r"^namespace ([\w.]+)$", text, re.M)
        require(namespaces == ["PhaseSix"], "Namespace in " + rel)
        declared = re.findall(r"^(?:theorem|lemma) ([^\s]+)", text, re.M)
        reported = []
        for line, word in enumerate(text.splitlines(), 1):
            if word.startswith("#print axioms "):
                short = word.split()[-1]
                expected[rel, line] = short
                reported.append(short.removeprefix("PhaseSix."))
        require(reported and sorted(declared) == sorted(reported)
                and len(reported) == text.count("#print axioms "), "Axiom coverage " + rel)
    require(set(EXPECTED) == modules and len(modules) == TOTAL_MODULES and len(set(expected.values())) == len(expected)
            == TOTAL_REPORTS, "Inventory changed")
    print("PASS", len(modules), "modules,", len(expected), "public theorem sites", flush=True)
    graph = {}
    for name in modules:
        text = (root / (name + ".lean")).read_text()
        graph[name] = set(re.findall(r"^import (\w+)$", text, re.M))
        require(graph[name] <= modules, "Unrecognized local import")
    reached = {EXPECTED[-1]}
    for _ in modules:
        reached.update(set().union(*(graph[n] for n in reached)))
    require(reached == modules, "Incomplete import closure")
    return modules, expected


def check_record(line, expected):
    mt = LOCATION.fullmatch(line)
    require(mt is not None, "Unexpected diagnostic format " + line)
    pos = mt[1], int(mt[2])
    report = REPORT.fullmatch(mt[3])
    require(pos in expected and report is not None, "Unexpected axiom report " + line)
    name = report[1]
    short = expected[pos].removeprefix("_root_.")
    require(name == short, "Mismatched declaration " + line)
    return pos, name


def audit_builder(log, expected):
    observed, names = {}, set()
    for line in log.splitlines():
        if "depends on axioms:" not in line and "does not depend on any axioms" not in line:
            continue
        key, name = check_record(line, expected)
        require(key not in observed or observed[key] == line, "Inconsistent repeated report")
        if key not in observed:
            print(line, flush=True)
        observed[key] = line
        names.add(name)
    missing = set(expected) - set(observed)
    require(not missing, f"No report for {len(missing)} locations, e.g. {sorted(missing)[:4]}")
    require(set(ROOTS) <= names, "Absent endpoint reports " + str(sorted(set(ROOTS) - names)))
    print(
        "PASS",
        len(observed),
        "audited report sites, whitelist propext Classical.choice Quot.sound",
        flush=True,
    )


def check_kernel_coverage(group, records):
    require(
        set(records) == {"replaying " + m for m in group} and len(records) == len(group),
        "Incorrect kernel coverage\n" + "\n".join(records),
    )


def self_test(expected):
    sample = next(iter(expected))
    name = expected[sample]
    prefix = f"info: {sample[0]}:{sample[1]}:0: '{name}' depends on axioms: "
    check_record(prefix + "[propext, Classical.choice, Quot.sound]", expected)
    for bad in ("[propext, forbiddenAssumption]", "[sorryAx]"):
        try:
            check_record(prefix + bad, expected)
        except RuntimeError as err:
            require("Unexpected axiom report" in str(err), str(err))
        else:
            raise RuntimeError("Unsound axiom parser")
    require(FORBIDDEN.search("example : False := by admit") is not None, "Admission control")
    try:
        audit_builder("", expected)
    except RuntimeError as err:
        require("No report" in str(err), str(err))
    else:
        raise RuntimeError("Accepted missing reports")
    print("REJECT extra assumption, proof placeholder, admission and missing reports", flush=True)
    group = {"Theta", "Cutoff"}
    good = ["replaying Theta", "replaying Cutoff"]
    check_kernel_coverage(group, good)
    for broken in (good[:1], good + good[:1], good + ["replaying External"]):
        try:
            check_kernel_coverage(group, broken)
        except RuntimeError as err:
            require(str(err).startswith("Incorrect kernel coverage"), str(err))
        else:
            raise RuntimeError("Incomplete kernel log accepted")
    print("REJECT missing, repeated and unrequested kernel replay records", flush=True)


def build(project, modules, expected):
    objects = project / ".lake" / "build" / "lib" / "lean"
    require(
        not objects.exists() or not list(objects.rglob("*.olean")), "Local objects before build"
    )
    print("Running lake build", flush=True)
    lines, warns = [], 0
    with subprocess.Popen(
        ["lake", "build"],
        cwd=project,
        stderr=subprocess.STDOUT,
        stdout=subprocess.PIPE,
        text=True,
        bufsize=1,
    ) as job:
        for line in job.stdout:
            line = line.rstrip()
            if line.startswith("warning:"):
                warns += 1
            if (
                line.startswith("info: ")
                or "depends on axioms:" in line
                or "does not depend on any axioms" in line
            ):
                lines.append(line)
            elif not line.startswith("warning:") or warns <= 5:
                print(line, flush=True)
        require(job.wait() == 0, "lake build failed")
    log = "\n".join(lines)
    audit_builder(log, expected)
    built = {
        ".".join(f.relative_to(objects).with_suffix("").parts) for f in objects.rglob("*.olean")
    }
    require(modules == built, "Incorrect build coverage " + repr(sorted(modules ^ built)[:12]))
    check_dependencies(project)
    print("PASS lake build", len(built), "project objects,", warns, "warnings", flush=True)
    return objects


def environment(project, objects):
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip()
    paths = [Path(p).resolve() for p in path.split(os.pathsep) if p]
    require(objects.resolve() in paths, "Missing library search directory")
    result = dict(os.environ)
    result["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths)
    result["LEAN_NUM_THREADS"] = "1"
    return result


def negatives(root, project, env):
    fixture = project / "Invalid.lean"
    broken = root / "Negative.lean.txt"
    content = broken.read_bytes()
    require(not FORBIDDEN.search(content.decode()), "Invalid fixture")
    fixture.write_bytes(content)
    result = subprocess.run(
        ["lean", "-j1", "Invalid.lean"], cwd=project, env=env,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log = result.stdout
    locations = re.findall(r"^Invalid[.]lean:(\d+):\d+: error: (.*)$", log, re.M)
    expected = [j for j, line in enumerate(content.decode().splitlines(), 1)
                if line.startswith("  exact ")]
    require(result.returncode == 1 and log.count("error:") == 27 == len(expected)
            and [int(n) for n, _ in locations] == expected
            and all(text.startswith("Type mismatch") for _, text in locations),
            "Unexpected negative-test outcome\n" + log[-1600:])
    print("REJECT 27 altered conclusions and weakened hypotheses", flush=True)


def kernel(project, modules, env):
    def run(*args):
        result = subprocess.run(
            ["leanchecker", "-v", *args], cwd=project, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        require(result.returncode == 0, "Kernel rejected the proof\\n" + result.stdout)
        return result.stdout.splitlines()

    check_kernel_coverage(modules, run(*EXPECTED))
    print("PASS kernel replay", len(modules), "project modules", flush=True)
    entry = EXPECTED[-1]
    print("Starting kernel replay with all transitive imports", flush=True)
    require(run("--fresh", entry) == ["replaying " + entry + " with --fresh"],
            "Incomplete transitive replay")
    print("PASS leanchecker --fresh", entry, flush=True)
