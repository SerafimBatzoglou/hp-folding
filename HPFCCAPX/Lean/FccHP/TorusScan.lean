module

public import FccHP.TorusRecovery

/-! Compute the set of holes once, then test all gadgets against
that same set. This computes the original recovery function. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def failed (M : Scheme n m) (D : Finset (Arc n m)) (i : Fin m) :=
  ∃ p ∈ Finset.univ, ∃ s ∈ Finset.univ, down p ∧ up (across p s) ∧ arc M i p s ∈ D

instance failedDec (M : Scheme n m) (D : Finset (Arc n m)) (i : Fin m) :
    Decidable (failed M D i) := by unfold failed; infer_instance

@[noinline] def scan (M : Scheme n m) (D : Finset (Arc n m)) :=
  Finset.univ.filter (failed M D)

@[noinline] def readPhases (M : Scheme n m) (A : Finset (Face n m)) (B : Finset (Fin m)) :=
  @Finset.filter _ (fun i => lower M i (0,2) ∈ A) (fun i => inferInstanceAs
    (Decidable (lower M i (0,2) ∈ A))) (Finset.univ \ B)

def recoverScan (M : Scheme n m) (c : Selection (count n m)) :=
  let A := chosen M c
  readPhases M A (scan M (holes M A))

theorem recoverScan_eq (M : Scheme n m) (c : Selection (count n m)) :
    recoverScan M c = recover M c := by
  ext i
  simp only [recoverScan,recover,extract,Retain,readPhases,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
  rfl

end FccHP.Torus
