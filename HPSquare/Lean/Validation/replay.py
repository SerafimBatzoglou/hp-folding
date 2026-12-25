#!/usr/bin/env python3
"""Recreate the standalone challenge, solution, Comparator checks and con-leche replay.
Run in HPSquare/Lean. The temporary challenge placeholder is never a solution import.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
if Path.cwd().resolve() != BASE:
    raise SystemExit("Run from HPSquare/Lean")
OUT = BASE / ".lake/comparator-run"
CONFIG = HERE / "comparator.json"
PROFILE = HERE / "compare.sb"
STATEMENT = HERE / "Challenge.lean.in"
SPEC = HERE / "Spec.lean"
PROOF = HERE / "Solution.lean"
THEOREM = "SquareChallenge.squareHP"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# Lean v4.36.0, Lake/CLI/Check.lean: builtinTargets, named theorems,
# permitted axioms and primitiveTargets. No definition holes.
ROOTS = ("Quot Quot.mk Quot.lift Quot.ind " + THEOREM + " " + " ".join(AXIOMS) +
         " Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble"
         " Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList"
         " Char.ofNat List eagerReduce Nat String String.mk Char optParam"
         " autoParam semiOutParam outParam").split()
if json.loads(CONFIG.read_text()) != {
        "challenge_module": "Validation.Challenge", "solution_module": "Validation.Solution",
        "theorem_names": [THEOREM], "definition_names": [], "permitted_axioms": AXIOMS,
        "external_kernels": {"con-ron": ["con-ron", "--verified", "--jobs=2", "--progress=10000"]}}:
    raise SystemExit("Review the modified Comparator policy before running")

OUT.mkdir(parents=True, exist_ok=True)
(OUT / "Validation").mkdir(exist_ok=True)
os.environ.update(LEAN_NUM_THREADS="1", TMPDIR=str(OUT))
PREFIX = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
BIN = PREFIX / "bin"
os.environ["PATH"] = f"{BIN}:/usr/bin:/bin:" + os.environ["PATH"]
HAVE = subprocess.check_output([BIN / "lean", "--version"], text=True).strip()
if "4.36.0" not in HAVE or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in HAVE:
    raise SystemExit(f"Unexpected Lean build: {HAVE}")


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def source_hashes():
    files = [SPEC, PROOF, STATEMENT, BASE / "Scope.lean", CONFIG, PROFILE,
             BASE / "lean-toolchain", BASE / "lakefile.toml", BASE / "lake-manifest.json"]
    data = {str(f.relative_to(BASE)): sha(f) for f in files}
    src = [BASE / "SquareHP.lean", *sorted((BASE / "SquareHP").glob("*.lean"))]
    lines = "".join(f"{sha(f)}  {f.relative_to(BASE)}\n" for f in src)
    data["square_library"] = hashlib.sha256(lines.encode()).hexdigest()
    return data


def run(args, **kw):
    subprocess.run(args, check=True, **kw)


def compile_file(path, mod, loc, env, challenge=False):
    dest = loc / (mod.replace(".", "/") + ".olean")
    args = [BIN / "lean", "-j1", "-M4096", "-DautoImplicit=false"]
    if not challenge:
        args.append("-DwarningAsError=true")
    args += ["-R", loc if path.is_relative_to(loc) else BASE, "-o", dest, path]
    run(args, env=env)


def export(mod, path, env):
    tmp = path.with_suffix(".part")
    with tmp.open("wb") as stream:
        run([BIN / "leanexport", mod, "--", *ROOTS], env=env, stdout=stream)
    tmp.replace(path)
    print(path.name, path.stat().st_size, sha(path), flush=True)


def lean_env(at):
    paths = subprocess.check_output([BIN / "lake", "env", "printenv", "LEAN_PATH"],
                                    text=True).strip()
    return dict(os.environ, LEAN_PATH=f"{at}:{paths}")


def challenge(loc, name, spec, statement):
    work = loc / "Validation"
    work.mkdir(parents=True, exist_ok=True)
    env = lean_env(loc)
    if spec != SPEC:
        (work / "Spec.lean").write_text(spec)
        spec = work / "Spec.lean"
    compile_file(spec, "Validation.Spec", loc, env)
    # Lake compares theorem declarations with theorem declarations. The
    # placeholder belongs exclusively to the question, in this scratch tree.
    q = work / "Challenge.lean"
    q.write_text(statement + "  by sorry\n")
    compile_file(q, "Validation.Challenge", loc, env, challenge=True)
    export("Validation.Challenge", OUT / f"{name}.ndjson", env)


def dependencies():
    manifest = json.loads((BASE / "lake-manifest.json").read_text())
    pins = {}
    for pkg in manifest["packages"]:
        name = pkg["name"].removeprefix("«").removesuffix("»")
        loc = BASE / manifest["packagesDir"] / name
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=loc, text=True).strip()
        if head != pkg["rev"]:
            raise SystemExit(f"Unexpected revision of {pkg['name']}: {head}")
        run(["git", "diff", "--exit-code", "--quiet", "HEAD", "--"], cwd=loc)
        pins[name] = head
    return pins


def prepare():
    (OUT / "inputs.json").unlink(missing_ok=True)
    run([BIN / "lake", "build", "SquareHP"])
    pins = dependencies()
    src = source_hashes()
    challenge(OUT, "challenge", SPEC, STATEMENT.read_text())
    env = lean_env(OUT)
    compile_file(BASE / "Scope.lean", "Scope", OUT, env)
    compile_file(PROOF, "Validation.Solution", OUT, env)
    export("Validation.Solution", OUT / "solution.ndjson", env)
    if src != source_hashes():
        raise SystemExit("Inputs changed during export")
    write_json(OUT / "inputs.json", dict(lean=HAVE, sources=src, packages=pins, exports=hashes()))


def review():
    # A separate downstream file. No examples or review lemmas are premises
    # of the theorem being compared.
    before = check_export()
    file = HERE / "Review.lean"
    source = sha(file)
    compile_file(file, "Validation.Review", OUT, lean_env(OUT))
    if check_export() != before or sha(file) != source:
        raise SystemExit("Review inputs changed")
    write_json(OUT / "review.json", dict(exports=before, review=source))


def hashes():
    return {n: sha(OUT / f"{n}.ndjson") for n in ["challenge", "solution"]}


def check_export():
    old = json.loads((OUT / "inputs.json").read_text())
    if old != dict(lean=HAVE, sources=source_hashes(), packages=dependencies(), exports=hashes()):
        raise SystemExit("Sources or exports changed. Run prepare again.")
    return old["exports"]


def execute(name, cmd, config, question, answer, status, markers):
    # Judge only serialized streams. Never run the project's build in this step.
    tmp = OUT / "judge-tmp"
    tmp.mkdir(exist_ok=True)
    env = dict(PATH=f"{BIN}:/usr/bin:/bin", TMPDIR=str(tmp), LEAN_NUM_THREADS="1")
    if sys.platform == "darwin":
        cmd = ["/usr/bin/sandbox-exec", "-D", f"TOOLS={PREFIX}",
               "-D", f"CONFIG={config}", "-D", f"CHALLENGE={question}",
               "-D", f"SOLUTION={answer}", "-D", f"TEMP={tmp}", "-f", PROFILE, *cmd]
    log = OUT / f"{name}.log"
    report = OUT / f"{name}.json"
    report.unlink(missing_ok=True)
    t = time.monotonic()
    print(f"Starting {name}", flush=True)
    with log.open("w") as f, subprocess.Popen(cmd, env=env, cwd=tmp, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            f.write(line)
            f.flush()
        code = proc.wait()
    elapsed = round(time.monotonic() - t, 2)
    output = log.read_text()
    if code != status or not all(m in output for m in markers):
        raise SystemExit(f"{name} failed validation (exit {code}). Inspect {log}")
    write_json(report, dict(challenge=sha(question), solution=sha(answer),
                            seconds=elapsed, exit=code, log=sha(log)))
    print(f"{name}: expected exit {code} and diagnostics confirmed in {elapsed}s", flush=True)


def comparator(name, question, answer, error=None):
    cmd = [BIN / "lake", "-d", OUT / "judge-tmp", "comparator", f"--config={CONFIG}",
           f"--challenge-from-export={question}", f"--solution-from-export={answer}"]
    if sys.platform == "darwin":
        # Lake's built-in bwrap sandbox is Linux only. execute applies compare.sb.
        cmd.append("--inadvisably-no-sandbox")
    elif sys.platform != "linux":
        raise SystemExit("Only macOS and Linux configured")
    positive = ["(--verified)", "con-ron kernel accepts the solution",
                "Lean default kernel accepts the solution", "Your solution is okay!"]
    execute(name, cmd, CONFIG, question, answer, 1 if error else 0,
            [error] if error else positive)


def judge():
    before = check_export()
    comparator("judge", OUT / "challenge.ndjson", OUT / "solution.ndjson")
    if check_export() != before:
        raise SystemExit("Export changed during comparison")


def leche():
    """Supplemental run of the Lean implementation from the con-ron family."""
    before = check_export()
    sol = OUT / "solution.ndjson"
    tmp = OUT / "judge-tmp"
    tmp.mkdir(exist_ok=True)
    cmd = [BIN / "con-leche", "--verified", "--jobs=1", "--progress=5000", sol]
    if sys.platform == "darwin":
        cmd = ["/usr/bin/sandbox-exec", "-D", f"TOOLS={PREFIX}", "-D", f"CONFIG={CONFIG}",
               "-D", f"CHALLENGE={sol}", "-D", f"SOLUTION={sol}", "-D", f"TEMP={tmp}",
               "-f", PROFILE, *cmd]
    env = dict(PATH=f"{BIN}:/usr/bin:/bin", TMPDIR=str(tmp), LEAN_NUM_THREADS="1",
               LEAN_ABORT_ON_PANIC="1")
    log = OUT / "leche.log"
    report = OUT / "leche.json"
    report.unlink(missing_ok=True)
    start = time.monotonic()
    peak = 0
    with log.open("w") as f, subprocess.Popen(cmd, env=env, cwd=tmp, stdout=f,
                                               stderr=subprocess.STDOUT) as proc:
        try:
            while proc.poll() is None:
                rss = subprocess.run(["ps", "-p", str(proc.pid), "-o", "rss="],
                                     text=True, capture_output=True).stdout.strip()
                if rss:
                    peak = max(peak, int(rss))
                if peak > 4 * 1024 * 1024:
                    raise SystemExit("Stopping con-leche above 4 GiB RSS")
                time.sleep(1)
        finally:
            if proc.poll() is None:
                proc.terminate()
        code = proc.wait()
    elapsed = round(time.monotonic() - start, 2)
    output = log.read_text()
    print(output, flush=True)
    if (code or "con-leche: accepted " not in output or "(--verified)" not in output
            or check_export() != before):
        raise SystemExit(f"Inspect {log} (exit {code})")
    write_json(report, dict(solution=before["solution"], seconds=elapsed, exit=code,
                            log=sha(log), sampled_peak_rss_kib=peak))


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


def controls():
    before = check_export()
    question = OUT / "challenge.ndjson"
    answer = OUT / "solution.ndjson"
    comparator("placeholder", question, question, "Illegal axiom detected: 'sorryAx'")
    statement = STATEMENT.read_text()
    changed = replace_once(statement, "U.APX → U.reduces", "U.APX → True")
    challenge(OUT / "weaker", "weaker", SPEC, changed)
    comparator("weaker", OUT / "weaker.ndjson", answer,
               f"Challenge and solution theorem statement do not match: '{THEOREM}'")
    # Same theorem header as the genuine challenge in all these cases.
    for name, old, new, target in [
        ("backbone", "ij.1.val + 1 < ij.2.val", "ij.1.val < ij.2.val", "contacts"),
        ("ratio", "≤ r.val * contacts s p", "≥ r.val * contacts s p", "approximates"),
        ("timing", "Nonempty (TM0ComputableInPolyTime U.input tape (emit r))",
         "True", "Problem.reduces"),
        ("source", "0 < B ∧", "B = 1 ∧", "Problem.APX"),
    ]:
        changed = replace_once(SPEC.read_text(), old, new)
        challenge(OUT / name, name, changed, statement)
        comparator(name, OUT / f"{name}.ndjson", answer,
                   f"Const does not match between challenge and target 'SquareChallenge.{target}'")
    if check_export() != before:
        raise SystemExit("Export changed during controls")


if __name__ == "__main__":
    stages = dict(prepare=prepare, review=review, controls=controls, judge=judge, leche=leche)
    stage = sys.argv[1] if len(sys.argv) == 2 else "all" if len(sys.argv) == 1 else ""
    if stage == "all":
        for action in stages.values():
            action()
    elif stage in stages:
        stages[stage]()
    else:
        raise SystemExit("Usage: python3 Validation/replay.py [all|prepare|review|controls|judge|leche]")
