module

public import CubicHP.StackSigned

/-! Compute exact integer sums and use them as the three coordinates of a site. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Signed.sum {n : U → ℕ} {f : ∀ u, Fin (n u) → ℤ}
    (a : Count k x n)
    (p : ∀ (W : Type) (g : W → U) (z : W → Tape) (j : ∀ w, Fin (n (g w))),
      Fast (fun w => k (g w)) z (fun w => x (g w)) →
      Count (fun w => k (g w)) z (fun w => (j w).val) →
      Signed (fun w => k (g w)) z (fun w => f (g w) (j w))) :
    Signed k x (fun u => ∑ i, f u i) := by
  have b : Counts k x (fun u i => (f u i).toNat) := by
    apply Table.ofFn a
    intro W g z j src idx
    exact (p W g z j src idx).pos
  have c : Counts k x (fun u i => (-f u i).toNat) := by
    apply Table.ofFn a
    intro W g z j src idx
    exact (p W g z j src idx).neg
  apply Signed.diff b.sum c.sum
  intro u
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

structure Position (k : U → R) (x : U → Tape) (p : U → Site) : Prop where
  first : Signed k x (fun u => (p u).1)
  second : Signed k x (fun u => (p u).2.1)
  third : Signed k x (fun u => (p u).2.2)

namespace Position
variable {p q : U → Site}

theorem const (k : U → R) (x : U → Tape) (s : Site) : Position k x (fun _ => s) :=
  ⟨.const _ _ _,.const _ _ _,.const _ _ _⟩

theorem of_select (a : Selects k x p) : Position k x p :=
  ⟨⟨a.value (fun u => u.1.toNat),a.value (fun u => (-u.1).toNat)⟩,
    ⟨a.value (fun u => u.2.1.toNat),a.value (fun u => (-u.2.1).toNat)⟩,
    ⟨a.value (fun u => u.2.2.toNat),a.value (fun u => (-u.2.2).toNat)⟩⟩

theorem sub (a : Position k x p) (b : Position k x q) :
    Position k x (fun u => p u - q u) :=
  ⟨a.first.sub b.first,a.second.sub b.second,a.third.sub b.third⟩

theorem eq (a : Position k x p) (b : Position k x q) :
    Fast k x (fun u => [decide (p u = q u)]) := by
  apply ((a.first.eq b.first).andBits
    ((a.second.eq b.second).andBits (a.third.eq b.third))).congr
  intro u
  simp [Prod.ext_iff]

end Position

end CubicHP.Machine.Stack
