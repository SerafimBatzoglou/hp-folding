module

public import SquareHP.Berths

/-! Distinct wells on a common host have a whole intervening
    divider. Every frame square has width at least 60Z. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Strip
variable (A : Instance) {f i j : ℕ}

theorem bar_sizes (h : f ∈ A.stock.F) (g : ℕ) :
    30*A.s.unitZ ≤ A.stock.rad f g ∧ A.stock.rad f g ≤ 44*A.s.unitZ := by
  obtain ⟨x,y,z⟩ := A.fixed.labels h
  rw [Inventory.rad,ite_eq_left h]
  have b := frame_bounds A.fixed.scale x y z g
  exact ⟨b.1,b.2.1⟩

theorem bar_width (h : f ∈ A.stock.F) (lt : i < j) :
    extent (A.stock.rad f) i + 60*A.s.unitZ ≤ extent (A.stock.rad f) j := by
  induction j, lt using Nat.le_induction with
  | base =>
    rw [extent_succ]
    have := A.bar_sizes h i
    omega
  | succ j _ ih =>
    rw [extent_succ]
    have := A.bar_sizes h j
    have p : 0 < A.s.unitZ := A.fixed.scale.pos
    omega

theorem bar_full (h : f ∈ A.stock.F) : extent (A.stock.rad f) 10 = A.stock.width f :=
  (A.frame_info (A.frame_iff.mp h)).2.2.2.2

theorem bar_end (h : f ∈ A.stock.F) :
    extent (A.stock.rad f) 1 = 88*A.s.unitZ ∧
    extent (A.stock.rad f) 9 = A.stock.width f - 88*A.s.unitZ := by
  obtain ⟨_,_,a,b,c⟩ := A.frame_info (A.frame_iff.mp h)
  rw [show (10:ℕ) = 9+1 from rfl,extent_succ,b] at c
  rw [show (1:ℕ) = 0+1 from rfl,extent_succ,extent_zero,a]
  omega

namespace Assignment
variable {A} (P : A.Assignment)

theorem separated_slots (h : i ∈ A.objects) (u : j ∈ A.objects) (ne : i ≠ j)
    (eq : P.host i = P.host j) :
    P.toBar i < P.fromBar j ∨ P.toBar j < P.fromBar i := by
  obtain ⟨a,b⟩ := P.one_host h u ne eq
  have d : P.label i ≠ P.label j := by
    intro e
    apply ne (P.injective a b _)
    exact Prod.ext (((P.token_host a).1.symm.trans eq).trans (P.token_host b).1) e
  have x := P.well_id a
  have y := P.well_id b
  rw [eq] at x
  rw [toBar,toBar,ite_eq_left a,ite_eq_left b]
  omega

theorem well_bars (h : i ∈ A.stock.T) (g : ℕ) (lo : P.fromBar i ≤ g) (hi : g < P.toBar i) :
    A.stock.rad (P.host i) g = 30*A.s.unitZ + A.stock.code (P.label i) := by
  have f := P.sub (P.token_host h).2.1
  rw [toBar,ite_eq_left h] at hi
  rw [Inventory.rad,ite_eq_left f,frameRad]
  change _ = 30*A.stock.Z + _
  rcases P.well_id h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [b] <;> split_ifs <;> omega

end Assignment
end SquareHP.Rails.Instance
