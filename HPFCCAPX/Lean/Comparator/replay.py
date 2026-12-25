#!/usr/bin/env python3
"""Generate independent Comparator inputs, test rejection, then check the real solution."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGET = "FCCSpec.certified"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
# As in Lean 4.36.0, src/lean/lake/Lake/CLI/Check.lean, compareIt and primitiveTargets.
EXPORT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", TARGET, *AXIOMS] + """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
String.mk Char optParam autoParam semiOutParam outParam""".split()
PIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
QUESTION = "import FCCSpec\n\ntheorem FCCSpec.certified : FCCSpec.Claim := by sorry\n"
TOOLS = ["lean", "lake", "leanexport", "leanchecker", "con-ron"]


def require(test, why):
    if not test:
        raise RuntimeError(why)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for block in iter(lambda: src.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def output(*cmd):
    return subprocess.check_output(cmd, cwd=ROOT, text=True).strip()


def environment():
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME"):
        os.environ.pop(var, None)
    os.environ["LEAN_NUM_THREADS"] = "2"
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    prefix = Path(output("lean", "--print-prefix")).resolve()
    tools = prefix / "bin"
    require(output(tools / "lean", "--githash") == PIN, "unexpected Lean revision")
    # Resolve external kernels to the selected toolchain before any other PATH entry.
    os.environ["PATH"] = str(tools) + os.pathsep + os.environ["PATH"]
    require(Path(shutil.which("con-ron")).resolve() == (tools / "con-ron").resolve(),
            "wrong con-ron")
    cfg = json.loads((HERE / "comparator.json").read_text())
    require(cfg == dict(challenge_module="FCCChallenge", solution_module="FCCSolution",
                        theorem_names=[TARGET], definition_names=[], permitted_axioms=AXIOMS,
                        external_kernels={"con-ron": ["con-ron", "--verified", "--jobs=2",
                                                      "--progress=2000"]}), "changed verifier policy")
    return tools


def prepare(tools, out):
    subprocess.run([tools / "lake", "build", "FccHP.Hardness"], cwd=ROOT, check=True)
    paths = [Path(p).resolve() for p in output(tools / "lake", "env", "printenv",
                                               "LEAN_PATH").split(os.pathsep)]
    local = (ROOT / ".lake/build/lib/lean").resolve()
    require(local in paths, "project library missing from search path")
    packages = (ROOT / ".lake/packages").resolve()
    deps = [p for p in paths if packages in p.parents or tools.parent in p.parents]
    require(local not in deps, "challenge path contains the folding library")

    def generate(label, module, change=False):
        print("Building", label, flush=True)
        work = out / label
        work.mkdir()
        solution = module == "FCCSolution"
        search = [work] + (paths if solution else deps)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
        spec = (HERE / "FCCSpec.lean").read_text()
        if change:
            # Keep the outer theorem type fixed but count backbone contacts too.
            old = "ij.1.val + 1 < ij.2.val"
            require(spec.count(old) == 1, "control mutation needs updating")
            spec = spec.replace(old, "ij.1.val < ij.2.val")
        (work / "FCCSpec.lean").write_text(spec)
        names = ["FCCSpec"]
        if solution:
            for name in ["FCCBridge", "FCCSolution"]:
                shutil.copyfile(HERE / (name + ".lean"), work / (name + ".lean"))
                names.append(name)
        else:
            (work / "FCCChallenge.lean").write_text(QUESTION)
            names.append("FCCChallenge")
        for name in names:
            flags = ["-DautoImplicit=false"]
            if name != "FCCChallenge":
                flags.append("-DwarningAsError=true")
            subprocess.run([tools / "lean", *flags, "-o", name + ".olean", name + ".lean"],
                           cwd=work, env=env, check=True)
        if label == "challenge":
            shutil.copyfile(HERE / "SpecChecks.lean", work / "SpecChecks.lean")
            subprocess.run([tools / "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "SpecChecks.lean"], cwd=work, env=env, check=True)
        path = out / (label + ".ndjson")
        with path.open("xb") as f:
            subprocess.run([tools / "leanexport", module, "--", *EXPORT],
                           cwd=work, env=env, stdout=f, check=True)
        with path.open("rb") as f:
            require(json.loads(f.readline())["meta"]["lean"]["githash"] == PIN, "wrong export")
            if not solution:
                require(not any(b'"str":"FccHP"' in line for line in f),
                        "challenge uses a solution constant")
        print(label, path.stat().st_size, digest(path), flush=True)

    generate("challenge", "FCCChallenge")
    generate("backbone", "FCCChallenge", change=True)
    generate("solution", "FCCSolution")


def compare(tools, out, label, left, right, rejection=None):
    cfg = HERE / "comparator.json"
    cmd = [tools / "lake", "comparator", "--config", cfg,
           "--challenge-from-export", out / (left + ".ndjson"),
           "--solution-from-export", out / (right + ".ndjson")]
    # No Lake project is loaded at comparison time. Both arguments are data exports.
    if sys.platform == "darwin":
        cmd = ["/usr/bin/sandbox-exec", "-D", f"USERHOME={Path.home()}",
               "-D", f"TOOLCHAIN={tools.parent}", "-D", f"INPUT={out}",
               "-D", f"CONFIG={cfg}", "-D", f"WORK={out / 'tmp'}",
               "-f", HERE / "macos.sb", *cmd, "--inadvisably-no-sandbox"]
    elif sys.platform != "linux":
        raise RuntimeError("Run on Linux with bwrap or macOS with sandbox-exec")
    print("Comparator", label, flush=True)
    log = out / (label + ".log")
    with log.open("w") as f:
        proc = subprocess.run(cmd, cwd=out, stdout=f, stderr=subprocess.STDOUT)
    msg = log.read_text()
    print(msg, end="", flush=True)
    if rejection:
        require(proc.returncode == 1 and rejection in msg, "control failed: " + label)
    else:
        require(proc.returncode == 0 and all(s in msg for s in [
            "con-ron kernel accepts the solution", "Lean default kernel accepts the solution",
            "Your solution is okay!"]), "multi-kernel comparison did not pass")
    return proc.returncode


def main():
    require(sys.argv[1:] in ([], ["--controls-only"]), "usage: replay.py [--controls-only]")
    base = ROOT / ".lake" / "fcc-comparator"
    base.mkdir(exist_ok=True, parents=True)
    out = Path(tempfile.mkdtemp(dir=base)).resolve()
    print("Run directory", out, flush=True)
    (out / "tmp").mkdir()
    os.environ["TMPDIR"] = str(out / "tmp")
    tools = environment()
    prepare(tools, out)
    hashes = {p.name: digest(p) for p in sorted(out.glob("*.ndjson"))}
    results = {}
    results["placeholder"] = compare(tools, out, "placeholder", "challenge", "challenge",
                                     "Illegal axiom detected: 'sorryAx'")
    results["mismatch"] = compare(tools, out, "mismatch", "backbone", "solution",
                                  "Const does not match between challenge and target 'FCCSpec.contacts'")
    if not sys.argv[1:]:
        results["full"] = compare(tools, out, "full", "challenge", "solution")
    for name, h in hashes.items():
        require(digest(out / name) == h, "export changed during verification")
    files = ["FCCSpec.lean", "FCCBridge.lean", "FCCSolution.lean", "comparator.json",
             "macos.sb", "replay.py", "SpecChecks.lean"]
    receipt = dict(lean=PIN, platform=platform.system(), arch=platform.machine(),
                   library_tree=output("git", "rev-parse", "HEAD:HPFCCAPX/Lean/FccHP"),
                   tools={n: digest(tools / n) for n in TOOLS},
                   inputs={n: digest(HERE / n) for n in files},
                   manifest=digest(ROOT / "lake-manifest.json"),
                   exports=hashes, exit_codes=results,
                   logs={k: digest(out / (k + ".log")) for k in results})
    (out / "receipt.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print("Completed", list(results), "in", out)


if __name__ == "__main__":
    main()
