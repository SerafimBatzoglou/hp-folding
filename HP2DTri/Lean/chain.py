"""Join separately checked length intervals. Each step imports the previous
covered interval and the new coordinate and prefix proofs it actually uses.
"""
from layers import OUT,header

def generate():
    for n in range(1,72):
        with open(OUT/f'Chain{n}.lean','w') as f:
            modules=['Proof'+str(n)]
            if n<=34:
                modules.append('Open'+str(n))
            modules+=['PrefixProof','Proof0'] if n==1 else ['Chain'+str(n-1)]
            header(f,["Generated."+m for m in modules])
            earlier='start_ok.valid' if n==1 else f'cert{n-1}.new'
            print(f"theorem cert{n} : layer{n}.Checked := step{n} {earlier}",file=f)
            if n<=34:
                previous="start_ok.proved" if n==1 else f'complete{n-1}'
                print(f"""theorem complete{n} : Proved rule{n}.parent {n} :=
  finish (R := rule{n}) (n := {n-1}) {previous} answers{n} cert{n} path_ok root{n}.complete""",file=f)
            else:
                t="tasks34" if n==35 else "Tasks.empty"
                print(f"""theorem top{n} : stagePaid stage{n} := by decide +kernel
theorem complete{n} : Proved ⟨stage{n},Tasks.empty,false⟩ {n} :=
  from_paid (L := layer{n}) (tasks := {t}) (n := {n-1}) complete{n-1} cert{n} top{n}""",file=f)
            print("end Ratio.Band",file=f)

if __name__=="__main__": generate()
