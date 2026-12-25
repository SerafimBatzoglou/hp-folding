module

public import CubicHP.StackPosition

/-! Compute vector sums and the exact six-direction adjacency predicate on signed sites. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Position
variable {p q : U → Site}

theorem add (a : Position k x p) (b : Position k x q) :
    Position k x (fun u => p u + q u) :=
  ⟨a.first.add b.first,a.second.add b.second,a.third.add b.third⟩

theorem mem (a : Position k x p) (s : Finset Site) :
    Fast k x (fun u => [decide (p u ∈ s)]) := by
  induction s using Finset.induction_on with
  | empty => simpa using Fast.const k x [false]
  | @insert i s _ ih =>
    apply ((a.eq (.const k x i)).orBits ih).congr
    intro u
    simp

theorem adj (a : Position k x p) (b : Position k x q) :
    Fast k x (fun u => [decide (Adj (p u) (q u))]) := (b.sub a).mem dirs

theorem take {W : Type} {y : W → Tape} (a : Position k x p) (f : W → U)
    (h : Fast (fun w => k (f w)) y (fun w => x (f w))) :
    Position (fun w => k (f w)) y (fun w => p (f w)) :=
  ⟨a.first.take f h,a.second.take f h,a.third.take f h⟩

theorem sum {n : U → ℕ} {f : ∀ u, Fin (n u) → Site}
    (a : Count k x n)
    (p : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ w, Fin (n (g w))),
      Fast (fun w => k (g w)) z (fun w => x (g w)) →
      Count (fun w => k (g w)) z (fun w => (j w).val) →
      Position (fun w => k (g w)) z (fun w => f (g w) (j w))) :
    Position k x (fun u => ∑ i, f u i) := by
  constructor
  · simp only [Prod.fst_sum]
    exact Signed.sum a fun W g z j src idx => (p W g z j src idx).first
  · simp only [Prod.snd_sum,Prod.fst_sum]
    exact Signed.sum a fun W g z j src idx => (p W g z j src idx).second
  · simp only [Prod.snd_sum]
    exact Signed.sum a fun W g z j src idx => (p W g z j src idx).third

end Position

end CubicHP.Machine.Stack
