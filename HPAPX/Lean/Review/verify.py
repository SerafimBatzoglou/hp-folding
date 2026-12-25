"""Build the two Review modules separately, run Comparator, and test rejection.

Run after lake build in HPAPX/Lean. Only a new output directory is accepted.
The reviewed project and its pinned packages must be trusted for the build.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CONFIG = HERE / "comparator.json"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ROOTS = ["HPReview.target", "HPReview.reduction"]
# Export precisely the roots used by Lake.Check.compareIt in Lean 4.36.0.
PRIMITIVES = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
EXPORT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *ROOTS, *AXIOMS, *PRIMITIVES]
MAC = sys.platform == "darwin"


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024**2), b""):
            digest.update(block)
    return digest.hexdigest()


def source_digest():
    files = sorted((ROOT / "CubicHP").glob("*.lean"))
    lines = "".join(f"{sha(p)}  {p.relative_to(ROOT)}\n" for p in files)
    return hashlib.sha256(lines.encode()).hexdigest()


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def isolate(profile, params, cmd):
    if not MAC:
        return cmd
    flags = []
    for name, path in params.items():
        flags.extend(["-D", f"{name}={path}"])
    return ["/usr/bin/sandbox-exec", *flags, "-f", HERE / profile, *cmd]


class Audit:
    def __init__(self, work):
        require(MAC or sys.platform.startswith("linux"), "use macOS or Linux")
        self.work = work
        self.toolchain = Path(output("lean", "--print-prefix")).resolve()
        self.bin = self.toolchain / "bin"
        self.cfg = json.loads(CONFIG.read_text())
        require(self.cfg["permitted_axioms"] == AXIOMS and self.cfg["theorem_names"] == ROOTS
                and self.cfg["definition_names"] == [], "unexpected configuration")
        require(set(self.cfg["external_kernels"]) == {"Lean paranoid", "con-leche", "con-ron"},
                "expected three external kernels")
        self.paths = [Path(p).resolve() for p in
                      output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep) if p]
        self.packages = ROOT / ".lake/packages"
        self.proof = ROOT / ".lake/build/lib/lean"
        require((self.proof / "CubicHP/APXHardness.olean").is_file(), "run lake build")
        require(all(p.is_relative_to(self.packages) or p.is_relative_to(self.toolchain)
                    or p == self.proof for p in self.paths), "unexpected LEAN_PATH")
        self.env = {"PATH": f"{self.bin}:/usr/bin:/bin", "LEAN_SYSROOT": str(self.toolchain),
                    "LAKE_HOME": str(self.toolchain), "LEAN_NUM_THREADS": "2",
                    "RAYON_NUM_THREADS": "2", "LEAN_ABORT_ON_PANIC": "1"}
        tools = ["lake", "lean", "leanexport", "leanchecker"]
        tools += [v[0] for v in self.cfg["external_kernels"].values()]
        self.tools = {t: self.bin / t for t in tools}
        lean = output(self.bin / "lean", "--version")
        require("version 4.36.0," in lean, lean)
        self.receipt = {
            "toolchain": lean, "platform": platform.system() + "-" + platform.machine(),
            "comparator_isolation": "macOS sandbox-exec" if MAC else "Linux bwrap",
            "tool_sha256": {t: sha(self.tools[t]) for t in tools},
            "source_digest": source_digest(),
            "input_sha256": {str(f.relative_to(ROOT)): sha(f) for f in
                             sorted([*HERE.glob("*.lean"), *HERE.glob("*.sb"), CONFIG,
                                     HERE / "verify.py", ROOT / "lean-toolchain",
                                     ROOT / "lake-manifest.json", ROOT / "lakefile.toml"])},
            "theorems": ROOTS, "permitted_axioms": AXIOMS,
            "exports": {}, "controls": {},
        }

    def build(self, label, mutation=None):
        solution = label == "Solution"
        modules = ["Statement", "Geometry", "Encoding", "Machines", "Solution", "Check"] \
            if solution else ["Statement", "Challenge"]
        probe = label == "Probe"
        if probe:
            modules = ["Probe"]
        d = self.work / label
        (d / "Review").mkdir(parents=True)
        paths = self.paths if solution else [
            p for p in self.paths if p != self.proof and not p.is_relative_to(self.packages / "np-complete")]
        env = dict(self.env, TMPDIR=str(d), HOME=str(d),
                   LEAN_PATH=os.pathsep.join(map(str, [d, *paths])))
        params = {"TOOLCHAIN": self.toolchain, "PACKAGES": self.packages,
                  "PROOF": self.proof if solution else d, "WORK": d}
        dest = self.work / (label + ".ndjson")
        print("Building", label, flush=True)
        with (self.work / f"{label}.build.log").open("w") as log:
            for m in modules:
                name = f"Review/{m}.lean"
                if probe:
                    src = ("theorem HPReview.target : True := True.intro\n"
                           "theorem HPReview.reduction : (2 : Nat) = 2 := rfl\n")
                else:
                    src = (ROOT / name).read_text()
                if m == "Statement" and mutation:
                    old, new = mutation
                    require(src.count(old) == 1, f"ambiguous mutation of {old}")
                    src = src.replace(old, new)
                (d / name).write_text(src)
                cmd = [self.bin / "lean", "-DautoImplicit=false"]
                if m != "Challenge":
                    cmd.append("-DwarningAsError=true")
                cmd.extend(["-o", f"Review/{m}.olean", name])
                subprocess.run(isolate("build.sb", params, cmd), cwd=d, env=env,
                               stdout=log, stderr=subprocess.STDOUT, check=True)
            module = self.cfg["solution_module" if solution else "challenge_module"]
            if probe:
                module = "Review.Probe"
            cmd = [self.bin / "leanexport", module, "--", *EXPORT]
            with dest.open("xb") as out:
                subprocess.run(isolate("build.sb", params, cmd), cwd=d, env=env,
                               stdout=out, stderr=log, check=True)
        self.receipt["exports"][label] = {"bytes": dest.stat().st_size, "sha256": sha(dest)}
        print(label, self.receipt["exports"][label], flush=True)
        return dest

    def judge(self, label, challenge, solution, expected=None):
        print("Running Comparator", label, flush=True)
        log = self.work / f"{label}.log"
        # No evaluation of project code or project configuration by Comparator.
        cmd = [self.bin / "lake", "comparator", f"--config={CONFIG}",
               f"--challenge-from-export={challenge}", f"--solution-from-export={solution}"]
        with tempfile.TemporaryDirectory(dir=self.work) as td, log.open("x") as f:
            if MAC:
                # bwrap is Linux-only. Apply the outer OS profile to the entire process tree.
                cmd.append("--inadvisably-no-sandbox")
            cmd = isolate("judge.sb", {"TOOLCHAIN": self.toolchain, "TEMP": td,
                          "CHALLENGE": challenge, "SOLUTION": solution, "CONFIG": CONFIG}, cmd)
            t = time.monotonic()
            ret = subprocess.run(cmd, cwd=td, env=dict(self.env, TMPDIR=td, HOME=td),
                                 stdout=f, stderr=subprocess.STDOUT)
        sec = round(time.monotonic() - t, 2)
        text = log.read_text()
        verdict = "Your solution is okay!"
        kernels = [*self.cfg["external_kernels"], "Lean default"]
        if expected == "bad proof":
            require(ret.returncode == 1 and verdict not in text and
                    all(f"{k} kernel rejected the solution" in text for k in kernels),
                    f"missing kernel rejection in {log}")
            self.receipt["controls"][label] = {"exit": ret.returncode, "rejected_by": kernels}
            print("Each kernel rejected the ill-typed proof", flush=True)
            return
        if expected is not None:
            require(ret.returncode == 1 and expected in text and verdict not in text
                    and "kernel on solution" not in text, f"wrong rejection in {log}")
            self.receipt["controls"][label] = {"exit": ret.returncode, "diagnostic": expected}
            print("Rejected as expected", expected, flush=True)
            return
        require(ret.returncode == 0 and verdict in text and "Skipped exported" not in text, f"Comparator did not accept, see {log}")
        for name in kernels:
            require(text.splitlines().count(f"{name} kernel accepts the solution") == 1,
                    f"missing acceptance from {name}")
        for name in ("con-leche", "con-ron"):
            require(re.search(rf"{name}: accepted [1-9][0-9]* declarations \(--verified\)", text),
                    f"missing verified verdict from {name}")
        self.receipt[label] = {"exit": ret.returncode, "verdict": verdict,
                               "kernels": kernels, "seconds": sec, "log_sha256": sha(log)}
        print(verdict, flush=True)

    def kernel_controls(self):
        # Verify a tiny export, then replace one proof with its proposition.
        # Type and all referenced definitions stay fixed. Only the kernel should reject it.
        good = self.build("Probe")
        self.judge("probe_acceptance", good, good)
        bad = self.work / "BadProof.ndjson"
        names = {0: ""}
        count = 0
        with good.open("rb") as source, bad.open("xb") as out:
            for line in source:
                obj = json.loads(line)
                if "in" in obj:
                    seg = obj.get("str", obj.get("num"))
                    names[obj["in"]] = (names[seg["pre"]] + "." +
                                        str(seg.get("str", seg.get("i")))).lstrip(".")
                if "thm" in obj and names[obj["thm"]["name"]] == "HPReview.target":
                    obj["thm"]["value"] = obj["thm"]["type"]
                    line = json.dumps(obj, separators=(",", ":")).encode() + b"\n"
                    count += 1
                out.write(line)
        require(count == 1, "wrong number of probe edits")
        self.receipt["exports"]["BadProof"] = {"bytes": bad.stat().st_size, "sha256": sha(bad)}
        self.judge("BadProof", good, bad, "bad proof")

    def run(self):
        self.kernel_controls()
        challenge = self.build("Challenge")
        solution = self.build("Solution")
        # Mutate definitions reachable from the statement without changing its name or outer type.
        cases = [
            ("Consecutive", "i.val + 1 < j.val", "i.val < j.val", "contacts"),
            ("Unbounded", "∃ P : Polynomial ℕ, computesWithin src dst (fun n t => t ≤ P.eval n)",
             "computesWithin src dst (fun _ _ => True)", "poly"),
        ]
        for label, old, new, name in cases:
            changed = self.build(label, (old, new))
            self.judge(label, changed, solution,
                       f"Const does not match between challenge and target 'HPReview.{name}'")
        self.judge("Unproved", challenge, challenge, "Illegal axiom detected: 'sorryAx'")
        self.judge("comparator", challenge, solution)
        require(self.receipt["source_digest"] == source_digest(), "proof sources changed")
        for label, record in self.receipt["exports"].items():
            require(sha(self.work / (label + ".ndjson")) == record["sha256"],
                    f"{label} changed during verification")
        for name, digest in self.receipt["input_sha256"].items():
            require(sha(ROOT / name) == digest, f"{name} changed during verification")
        for name, digest in self.receipt["tool_sha256"].items():
            require(sha(self.tools[name]) == digest, f"{name} changed during verification")
        result = self.work / "receipt.json"
        result.write_text(json.dumps(self.receipt, indent=2, sort_keys=True) + "\n")
        print("Verified", result)


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: python3 -B Review/verify.py NEW_OUTPUT_DIRECTORY")
    work = Path(sys.argv[1]).resolve()
    work.mkdir(mode=0o700)
    Audit(work).run()
