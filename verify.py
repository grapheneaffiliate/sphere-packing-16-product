"""One fail-closed entry point. The certificate checkers have no optimizer dependencies."""
import os
import time
import tempfile
import json
import shutil
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
LOCK=ROOT/'SHA256SUMS'
CHECKS=['exact.py','binding.py','frames.py']
MODULES=["Remove", "Balance", "Drop", "SixGrid", "SignedDigit", "GramSix", "Expansion", "OrbitSix", "ProductBase", "FrameData", "VectorSix", "WeightSix", "EncodeSix", "SharpGrid", "BallWindow", "CountMotif", "VolumeCover", "VolumeMotif", "PeriodSix", "LiftSix", "PeriodicSix", "GridClass", "AllSix", "WordCRT", "ProjectCRT", "SplitColumn", "SplitGram", "CostProduct", "ScanProduct", "GroupCRT", "LiftGroup", "CodeGroup", "CellVolume", "SizeCases", "TableP0T11", "TableP1T10", "TableP3T9", "TableP5T8", "TableP6T7", "TableP8T6", "TableP9T5", "TableP11T4", "TableP12T0", "ProductMaximum", "SixFrame", "IntegralMaximum"]
FILES=set(CHECKS) | {
    'THEOREMS.md','CITATION.cff','NOTICE','LICENSE','.gitignore','.gitattributes','.zenodo.json','paper.py',
    'tables/candidate0x11.json','tables/candidate1x10.json','tables/candidate3x9.json','tables/candidate5x8.json','tables/nopre6x7.json','tables/candidate8x6.json','tables/candidate9x5.json','tables/candidate11x4.json','tables/candidate12x0.json','README.md','PROOF.md','verify.py','dependencies.py','formal.py','Negative.lean.txt',
    'lean/lean-toolchain','lean/lakefile.toml','lean/lake-manifest.json'
} | {'lean/'+s+'.lean' for s in MODULES}

def manifest(raw):
    expected={}
    for line in raw.decode('ascii').splitlines():
        digest,sep,name=line.partition('  ')
        if not sep or not re.fullmatch('[a-f0-9]{64}',digest) or name not in FILES or name in expected:
            raise ValueError('Unexpected manifest entry')
        expected[name]=digest
    if set(expected)!=FILES:
        raise ValueError('Missing source')
    listed={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
            if p.is_file() and '.git' not in p.relative_to(ROOT).parts}
    if any(p.is_symlink() for p in ROOT.rglob('*') if '.git' not in p.relative_to(ROOT).parts):
        raise ValueError('Symlink not permitted')
    if listed!=FILES|{'SHA256SUMS'} or LOCK.is_symlink() or (ROOT/'lean').is_symlink():
        raise ValueError('Unexpected files or paths')
    for name,digest in expected.items():
        f=ROOT/name
        if f.is_symlink() or sha256(f.read_bytes()).hexdigest()!=digest:
            raise ValueError('Changed source '+name)

def verify_lock():
    raw=LOCK.read_bytes()
    manifest(raw)
    print('PASS',len(FILES),'source hashes. Manifest SHA-256',sha256(raw).hexdigest(),flush=True)
    for changed in [raw.split(b'\n',1)[1],raw+raw,(b'1' if raw[:1]==b'0' else b'0')+raw[1:]]:
        try:manifest(changed)
        except ValueError:continue
        raise AssertionError('Accepted altered lock')
    print('REJECT incomplete, duplicated and bit-altered manifest',flush=True)
    return raw


sys.path.insert(0,str(ROOT))
import dependencies
from dependencies import require
import formal


def metadata(c,z):
    assert c["title"] == z["title"] == c["preferred-citation"]["title"] == TITLE
    assert c["authors"] == [{"family-names":"McGirl","given-names":"Timothy"}]
    assert z["creators"] == [{"name":"McGirl, Timothy"}]
    assert c["abstract"] == z["description"]
    assert c["version"] == z["version"] == "1.0.0"
    assert z["publication_date"] == c["date-released"] == "2026-12-27"
    assert z["publication_type"] == "preprint" and z["upload_type"] == "publication"
    assert z["license"] == "other-closed" and "AI-assisted" in z["notes"]
    assert c["repository-code"] == REPO
    assert z["related_identifiers"] == [{"identifier":RELEASE,"relation":"isSupplementedBy"}]
    assert z["doi"] == c["doi"] == c["preferred-citation"]["doi"] == DOI
    assert c["preferred-citation"]["url"] == "https://doi.org/"+DOI
    assert c["preferred-citation"]["authors"] == c["authors"]
    assert "https://doi.org/"+DOI in (ROOT/"paper.py").read_text()


def check_scope():
    # Read the same prose used for the PDF, and the formal statement guide.
    from fractions import Fraction as Q
    guide = (ROOT/"THEOREMS.md").read_text()
    proof = (ROOT/"PROOF.md").read_text()
    if REPO.endswith("-product"):
        target = next(line for line in guide.splitlines() if "[six_frame]" in line)
        tests = [
            (target,"Separation at least two, ", ""),
            (proof,"physical coordinate differences multiplied by $s$","coordinate differences"),
        ]
        # The fine grid has an integral pairing with the frame, yet covers
        # all space by unit balls. Its spacing is too small for the bound.
        min_sq = Q(1,6)
        radius_sq = 16 * min_sq / 4
        assert 6 * min_sq == 1 and min_sq < 4 and radius_sq == Q(2,3) < 1
        # Coordinate differences in the period-six alphabet are scaled.
        delta = [2]*6+[0]*10
        assert all(-3 <= x < 3 for x in delta)
        assert sum(Q(x*x,6) for x in delta) == 4
        assert sum(x*x for x in delta) == 24
        assert "six_frame" in (ROOT/"lean/SixFrame.lean").read_text()
        assert "(d : spaced (L:Set V))" in (ROOT/"lean/SixFrame.lean").read_text()
    else:
        tests = [
            (proof, "on the admitted types", "on all types"),
            (proof, "For every admitted $t$", "For every $t$"),
        ]
        from math import comb
        T = [(a,b,c,16-a-b-c) for a in range(17) for b in range(17-a)
             for c in range(17-a-b)]
        def allowed(t):
            a,b,c,d=t
            m=b+4*c+9*d
            return m in (0,24,36) or m>=47 or (m>=27 and m%2==1)
        assert len(T) == comb(19,3) == 969
        assert sum(map(allowed,T)) == 720
        assert sum(allowed(t) and allowed(t[::-1]) for t in T) == 483
    for text,required,wrong in tests:
        def check(document):
            assert document.count(required)==1
        check(text)
        try:
            check(text.replace(required,wrong))
        except AssertionError:
            continue
        raise RuntimeError("Altered theorem scope accepted")
    print("PASS normalization and hypotheses. REJECT two scope changes",flush=True)


def check_edition():
    check_scope()
    c,z=[json.loads((ROOT/name).read_text()) for name in ["CITATION.cff",".zenodo.json"]]
    metadata(c,z)
    for key,bad in (("license","mit"),("version","1.0.1"),("creators",[]),("title","other"),("doi","10.5281/zenodo.0")):
        try:
            metadata(c,dict(z,**{key:bad}))
        except AssertionError:
            continue
        raise RuntimeError("Invalid edition accepted")
    for name in ("README.md","PROOF.md","THEOREMS.md"):
        body=(ROOT/name).read_text()
        assert body.startswith("# "+TITLE+"\n")
        body = re.sub(r"\$\$.*?\$\$|\$[^$]*\$", "", body, flags=re.S)
        for url in re.findall(r"\]\(([^)\s]+)\)",body):
            if url.startswith("#") or url in (REPO,RELEASE,"https://doi.org/"+DOI,PAPER,SOURCE):
                continue
            assert (ROOT/url).exists() and (ROOT/url).resolve().is_relative_to(ROOT),url
    home = (ROOT/"README.md").read_text()
    for url in (PAPER,SOURCE,RELEASE,"https://doi.org/"+DOI):
        assert "]("+url+")" in home
    print("PASS edition, DOI and links. REJECT five metadata changes",flush=True)


def exact(scratch):
    check_edition()
    for name in CHECKS:
        print("Checking",name,flush=True)
        subprocess.run([sys.executable,"-IBS",name],cwd=ROOT,stdin=subprocess.DEVNULL,check=True)
    subprocess.run([sys.executable,"-IBS","paper.py",str(scratch/"reading.pdf")],
                   cwd=ROOT,stdin=subprocess.DEVNULL,check=True)


TITLE = 'Product packings and lattices with a 6-frame in dimension 16'
REPO = 'https://github.com/grapheneaffiliate/sphere-packing-16-product'
RELEASE = REPO + '/releases/tag/v1.0.0'
DOI = '10.5281/zenodo.25693065'
PAPER = 'https://zenodo.org/records/25693065/files/sphere-packing-16-product-v1.0.0.pdf?download=1'
SOURCE = 'https://zenodo.org/records/25693065/files/sphere-packing-16-product-v1.0.0.zip?download=1'

def output(*cmd):
    return subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT, cwd=ROOT / "lean").strip()


def toolchain():
    version = output("lean", "--version")
    require(
        version.startswith("Lean (version 4.37.1,")
        and "6be762c4573d467cf3159beda61a8e74cc269a36" in version,
        "Expected Lean 4.37.1 release",
    )
    directory = Path(output("lean", "--print-prefix")).resolve() / "bin"
    for name in ("lean", "lake", "leanchecker"):
        require((directory / name).is_file(), "Missing tool " + name)
    return directory


def isolate(directory, home, temp, jobs):
    keep = {
        "http_proxy",
        "https_proxy",
        "no_proxy",
        "all_proxy",
        "ssl_cert_file",
        "ssl_cert_dir",
        "git_ssl_cainfo",
        "curl_ca_bundle",
        "requests_ca_bundle",
        "path",
        "lang",
        "lc_all",
        "term",
    }
    env = {k: v for k, v in os.environ.items() if k.lower() in keep}
    bins = [str(directory)] + [p for p in env["PATH"].split(os.pathsep) if os.path.isabs(p)]
    home.mkdir()
    temp.mkdir()
    env.update(
        PATH=os.pathsep.join(bins),
        HOME=str(home),
        TMPDIR=str(temp),
        TZ="UTC",
        GIT_TERMINAL_PROMPT="0",
        GIT_CONFIG_NOSYSTEM="1",
        LEAN_NUM_THREADS=str(jobs),
        PYTHONDONTWRITEBYTECODE="1",
        NO_COLOR="1",
        LC_ALL="C.UTF-8",
    )
    os.environ.clear()
    os.environ.update(env)
    tempfile.tempdir = str(temp)


def system_report(jobs):
    print(
        "PLATFORM", platform.system(), platform.release(), platform.machine(), platform.libc_ver()
    )
    print("CPUs visible", os.cpu_count(), "jobs", jobs)
    if shutil.which("lscpu"):
        for line in output("lscpu").splitlines():
            if line.split(":")[0] in (
                "Model name",
                "Core(s) per socket",
                "Thread(s) per core",
                "Socket(s)",
            ):
                print(line)
    if hasattr(os, "sysconf"):
        print(
            "Physical memory reported in bytes",
            os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"),
        )
    group = Path(os.sep) / "sys" / "fs" / "cgroup"
    for name in ("cpu.max", "memory.max"):
        if (group / name).is_file():
            print("Resource limit", name, (group / name).read_text().strip())
    print("Python", sys.version)
    for cmd in [
        ("git", "--version"),
        ("lean", "--version"),
        ("lake", "--version"),
        ("pdflatex", "--version"),
        ("pdftotext", "-v"),
        ("pandoc", "--version"),
    ]:
        print(output(*cmd).splitlines()[0])
    print("leanchecker bundled with Lean", flush=True)



def main():
    start = time.monotonic()
    require(len(sys.argv) == 1 and sys.flags.isolated and sys.flags.no_site
            and sys.dont_write_bytecode and not sys.flags.optimize and __debug__,
            "Run python3 -IBS verify.py without options")
    require(sys.version_info >= (3, 10), "Python 3.10 or newer required")
    jobs = int(os.environ.get("CHECK_JOBS", "2"))
    require(jobs > 0, "CHECK_JOBS must be positive")
    directory = toolchain()
    initial = verify_lock()
    modules, expected = formal.inventory(ROOT / "lean")
    require(formal.EXPECTED==MODULES, "Module inventory mismatch")
    formal.self_test(expected)
    with tempfile.TemporaryDirectory(prefix="grid16-") as tmp:
        scratch = Path(tmp).resolve()
        require(not scratch.is_relative_to(ROOT), "Set TMPDIR outside the source tree")
        project = scratch / "lean"
        isolate(directory, scratch / "home", scratch / "temp", jobs)
        system_report(jobs)
        shutil.copytree(ROOT / "lean", project)
        with ThreadPoolExecutor(max_workers=2) as work:
            arith = work.submit(exact, scratch)
            pin = work.submit(dependencies.prepare, project)
            arith.result()
            pin.result()
        objects = formal.build(project, modules, expected)
        env = formal.environment(project, objects)
        formal.negatives(ROOT, project, env)
        formal.kernel(project, modules, env)
        dependencies.check_dependencies(project)
    require(LOCK.read_bytes()==initial, "Changed inventory")
    manifest(initial)
    print("PASS", TITLE, "in", round(time.monotonic() - start, 2), "seconds", flush=True)


if __name__ == "__main__":
    main()
