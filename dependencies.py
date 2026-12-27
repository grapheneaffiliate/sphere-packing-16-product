"""Fetch each public Git dependency at exactly the manifest revision."""

from pathlib import Path
import json
import re
import subprocess


def require(value, message):
    if not value:
        raise RuntimeError(message)


def run(cmd, cwd):
    subprocess.run(cmd, check=True, cwd=cwd)


def git(directory, *args):
    return subprocess.check_output(["git", *args], text=True, cwd=directory).strip()


def check_pin(package, revision, origin, dirty):
    name = package["name"]
    require(revision == package["rev"], f"Revision of {name}")
    require(origin == package["url"], f"Origin of {name}")
    require(not dirty, f"Dirty package {name}")


def pin_controls(package):
    name = package["name"]
    revision, origin = package["rev"], package["url"]
    check_pin(package, revision, origin, "")
    for rev, url, dirty, message in (
        (("1" if revision[0] == "0" else "0") + revision[1:], origin, "", "Revision of " + name),
        (revision, origin + ".changed", "", "Origin of " + name),
        (revision, origin, " M Main.lean", "Dirty package " + name),
    ):
        try:
            check_pin(package, rev, url, dirty)
        except RuntimeError as err:
            require(str(err) == message, str(err))
        else:
            raise RuntimeError("Accepted mutated dependency")
    print("REJECT changed dependency revision, remote and source", flush=True)


def check_dependencies(project):
    for package in json.loads((project / "lake-manifest.json").read_text())["packages"]:
        name = package["name"]
        path = project / ".lake" / "packages" / name
        check_pin(
            package,
            git(path, "rev-parse", "HEAD"),
            git(path, "remote", "get-url", "origin"),
            git(path, "status", "--porcelain", "--untracked-files=no"),
        )
        print("PIN", name, package["rev"], flush=True)


def prepare(project):
    packages = project / ".lake" / "packages"
    packages.mkdir(parents=True, exist_ok=False)
    pins = json.loads((project / "lake-manifest.json").read_text())["packages"]
    require(len(pins) == len({p["name"] for p in pins}) == 9, "Dependency list changed")
    pin_controls(pins[0])
    for package in pins:
        name, rev, url = (package[key] for key in ("name", "rev", "url"))
        require(
            package["type"] == "git"
            and re.fullmatch(r"\w+", name)
            and re.fullmatch(r"[a-f0-9]{40}", rev)
            and re.fullmatch(
                r"https://github[.]com/(?:leanprover|leanprover-community)/[\w.-]+", url
            ),
            "Unexpected dependency entry",
        )
        path = packages / name
        print("Fetching", name, rev, flush=True)
        path.mkdir()
        run(["git", "init", "--quiet"], path)
        run(["git", "remote", "add", "origin", url], path)
        for i in range(3):
            try:
                run(["git", "fetch", "--quiet", "--depth=1", "origin", rev], path)
                break
            except subprocess.CalledProcessError:
                if i == 2:
                    raise
        run(["git", "checkout", "--quiet", "--detach", rev], path)
    check_dependencies(project)
    imports = re.compile(
        r"^(?:(?:public|meta|private) )*import\s+(?:all\s+)?(Mathlib[.][\w.]+)", re.M
    )
    deps = sorted(
        {m for f in (project).glob("*.lean") for m in imports.findall(f.read_text())}
    )
    print("Fetching the Mathlib cache for", len(deps), "direct imports", flush=True)
    run(["lake", "exe", "cache", "get", *deps], project)
    check_dependencies(project)


if __name__ == "__main__":
    prepare(Path.cwd())
