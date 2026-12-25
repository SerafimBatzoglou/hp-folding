"""Run the arithmetic proofs and sensitivity checks with Lean and elan."""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
command = ["lean", "+leanprover/lean4:v4.36.0", "-j2"]
proof = root/"GapBounds.lean"
result = subprocess.run(command + [proof.name], cwd=root,
                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(result.stdout, end="")
result.check_returncode()
if "sorryAx" in result.stdout or "warning:" in result.stdout:
    raise SystemExit("Unexpected warning or axiom")


# The altered statements deliberately demand more than can be inferred
# from the displayed estimates. They are not proposed as replacement gaps.
faults = [
    ("square", "2*U < 10^12*Δ", "2*U < 10^11*Δ"),
    ("triangular", "    U < 10^11*Δ", "    U < 10^10*Δ"),
    ("cubic", "4*h < 10^22*Δ", "4*h < 10^21*Δ"),
    ("fcc", "12*h < 10^87*Δ", "12*h < 10^86*Δ"),
]
body = proof.read_text(encoding="utf-8")
for name, old, new in faults:
    if body.count(old) != 1:
        raise SystemExit("Unrecognized statement for " + name)
    body = body.replace(old, new)
with tempfile.TemporaryDirectory(dir=root) as folder:
    test = Path(folder)/"BadGaps.lean"
    test.write_text(body, encoding="utf-8")
    control = subprocess.run(command + [str(test.relative_to(root))], cwd=root,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if control.returncode == 0 or control.stdout.count("omega could not prove") != len(faults):
        raise SystemExit("Unexpected result of control build")
    for name, _, _ in faults:
        if not any("HPFour."+name+"'" in line and "sorryAx" in line
                   for line in control.stdout.splitlines()):
            raise SystemExit("Control did not fail at " + name)
        print(name, "control failed as expected")

    # Tactic failure alone does not demonstrate a false conclusion. Give Lean
    # explicit integer counterexamples to the modified conditional statements.
    # These are models of the arithmetic assumptions, not claims about folds.
    f = "10^18"
    n = "10^2400"
    x = "6*10^2394+1"
    h3 = f"56*K*{n}"
    h4 = f"50*q*M*{n}"
    examples = {
        "square": [f, f"{f}/81+1", f"14200000*{f}", "5*10^13"],
        "triangular": [f, f"{f}/500+1", f"120000*{f}", "3*10^12"],
        "cubic": [n, "1", x, h3, f"4*({h3})/10^21"],
        "fcc": [n, "1", x, h4, f"12*({h4})/10^86", f"48*({h4})/10^86", "0"],
    }
    original = proof.read_text(encoding="utf-8")
    refute = [original, "namespace HPFour"]
    for name, _, _ in faults:
        signature = body.split("theorem "+name+" ", 1)[1].split(" := by", 1)[0]
        binders, conclusion = signature.rsplit(" :", 1)
        binders = re.sub(r"\((\w+) :", r"(_\1 :", binders)
        args = " ".join("("+v+")" for v in examples[name])
        # The tuple ends in ' : Nat}', all other binders are hypotheses.
        premises = " (by decide +kernel)" * binders.split("}", 1)[1].count(" :")
        refute.append(f"""example (claim : ∀ {binders}, {conclusion}) : False := by
  have h := @claim {args}{premises}
  revert h
  decide +kernel
""")
    refute.append("end HPFour")
    test.write_text("\n".join(refute), encoding="utf-8")
    witness = subprocess.run(command + [str(test.relative_to(root))], cwd=root,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if witness.returncode or "sorryAx" in witness.stdout or "warning:" in witness.stdout:
        raise SystemExit(witness.stdout[:2000])
    print("Lean checked four explicit counterexamples to the altered arithmetic implications.")
