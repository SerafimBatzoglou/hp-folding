module

public import CubicHP.PairedTape

/-! Polynomial machines for padded threshold decisions give the required circuits, with a gate polynomial uniform over all threshold indices at fixed ratio. -/
@[expose] public section
namespace CubicHP.Machine

open NPComplete.CookLevin Sim Threshold BinarySource Ratios Amplify
variable {T : Task} (A : T.Approximation)

abbrev CheckInput := (x : T.Input) × Clause.Assignment (bits (length A x))
def checkTape (q : CheckInput A) := paired (T.enc q.1) q.2
def predicate (r : Factor) (j : Fin (levels A r)) (q : CheckInput A) :=
  let v := precision A.B r
  (source A q.1).test (v+1) v j.val (extract (length A q.1) q.2)

structure Check (r : Factor) (j : Fin (levels A r)) where
  tm : TM0ComputableInPolyTime (checkTape A) Computability.encodeBool (predicate A r j)
  enum : Enumeration tm.toTM0ComputableAux

namespace Check
variable {A} {r : Factor} {j : Fin (levels A r)} (H : Check A r j)

def time (x : T.Input) := H.tm.time.eval (2*x.val.length+1+bits (length A x))

def circuit (x : T.Input) : Circuit (bits (length A x)) :=
  H.enum.decision ⟨0,BinarySource.pos _⟩ (pattern (T.enc x) _) (H.time x)

theorem exact (x : T.Input) (z : Clause.Assignment (bits (length A x))) :
    (H.circuit x).run z = predicate A r j ⟨x,z⟩ := by
  have h := H.tm.outputsFun ⟨x,z⟩
  simp only [checkTape,pair_length,Task.enc,binary_length] at h
  exact H.enum.decision_pair _ _ _ h

open Polynomial
noncomputable def limit :=
  H.enum.quadratic.comp (H.tm.time.comp (2*X+1+(A.bound+(A.bound+1))))

theorem bound (x : T.Input) :
    (H.circuit x).gates ≤ H.limit.eval x.val.length := by
  simp only [limit,eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_one]
  exact H.enum.decision_cost _ _ _

end Check

variable {A}
def Checks (A : T.Approximation) := ∀ r j, Check A r j

noncomputable def fromChecks (H : Checks A) : Compiler A where
  program r x j := (H r j).circuit x
  exact _ x j z := (H _ j).exact x z
  limit r := ∑ j, (H r j).limit
  gates r x j := by
    rw [Polynomial.eval_finsetSum]
    exact ((H r j).bound x).trans
      (Finset.single_le_sum (f := fun i => (H r i).limit.eval x.val.length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

end CubicHP.Machine
