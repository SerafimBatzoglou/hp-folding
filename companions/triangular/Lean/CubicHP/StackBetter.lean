module

public import CubicHP.StackScores

/-! Select between a new candidate and a feasible incumbent with the original tie rule. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin BinarySource
variable {U R : Type} {k : U → R} {x : U → Tape} {T : Task} (A : T.Approximation)
  {i : U → T.Input} {v w : U → Candidate}

theorem prefer (h : Fast k x (fun u => T.enc (i u)))
    (p : Fast k x (fun u => binary (v u))) (q : Fast k x (fun u => binary (w u)))
    (ok : ∀ u, T.feasible (i u).val (w u) = true) :
    Fast k x (fun u => [(source A (i u)).better (v u) (w u)]) := by
  have valid := feasible A h p
  have l := safeValue A h p
  have r := value A h q ok
  have flag := (Fast.const k x [T.maximize]).guard (r.binaryLE l) (l.binaryLE r)
  have b : Fast k x (fun u =>
      [if T.maximize then decide (T.value (i u).val (w u) ≤ safe T (i u) (v u))
       else decide (safe T (i u) (v u) ≤ T.value (i u).val (w u))]) := by
    apply flag.congr
    intro u
    split <;> rfl
  apply (valid.andBits b).congr
  intro u
  cases e : T.feasible (i u).val (v u) <;>
    simp only [source,Task.instanceAt,Threshold.Instance.better,safe,e,
      Bool.false_and,Bool.true_and,ite_true]
  rfl

theorem pick (h : Fast k x (fun u => T.enc (i u)))
    (p : Fast k x (fun u => binary (v u))) (q : Fast k x (fun u => binary (w u)))
    (ok : ∀ u, T.feasible (i u).val (w u) = true) :
    Fast k x (fun u => binary (if (source A (i u)).better (v u) (w u) then v u else w u)) := by
  apply ((prefer A h p q ok).guard p q).congr
  intro u
  split <;> rfl

theorem length_call (h : Fast k x (fun u => T.enc (i u))) :
    Count k x (fun u => length A (i u)) := by
  apply ((Count.len h).eval A.bound).congr
  intro u
  simp only [Task.enc,binary_length,length]

end CubicHP.Machine.Stack
