module

public import SquareHP.Multiplicity

/-! Exact prefix widths and exclusion of both vertical orientations. -/
@[expose] public section
namespace SquareHP.Strip

def extent (r : ℕ → ℤ) (k : ℕ) := ∑ j ∈ Finset.range k, 2*r j
def along (v p : Site) := v.1*p.1 + v.2*p.2
def Horizontal (v : Site) := v = (1,0) ∨ v = (-1,0)

theorem extent_succ (r : ℕ → ℤ) (k : ℕ) :
    extent r (k+1) = extent r k+2*r k := Finset.sum_range_succ _ _

theorem along_shift {v : Site} (u : v ∈ dirs) (p : Site) (t : ℤ) :
    along v (shift p v t) = along v p+t := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl <;> simp [along,shift] <;> omega

structure Tangent (n : ℕ) (r : ℕ → ℤ) (p : ℕ → Site) (v : Site) (Q Z e : ℤ) : Prop where
  unit : v ∈ dirs
  step : ∀ j, j+1 < n → p (j+1) = shift (p j) v (r j+r (j+1))
  fits : ∀ j, j < n → Fits Q Z e (r j) (p j)

theorem Packing.tangent {ι : Type} {I D : Finset ι} {n : ι → ℕ} {r : ι → ℕ → ℤ}
    {p : ι → ℕ → Site} {v : ι → Site} {Q Z e : ℤ} {i : ι}
    (G : Packing I D n r p v Q Z e) (m : i ∈ I) (h : i ∉ D) :
    Tangent (n i) (r i) (p i) (v i) Q Z e :=
  ⟨G.unit i m h,G.step i m h,G.fits i m h⟩

namespace Tangent
variable {n k : ℕ} {r : ℕ → ℤ} {p : ℕ → Site} {v : Site} {Q Z e : ℤ}
  (G : Tangent n r p v Q Z e)
include G

theorem start (h : k < n) :
    along v (p k)-r k = along v (p 0)-r 0 + extent r k := by
  induction k with
  | zero => simp [extent]
  | succ k ih =>
    have := ih (by omega)
    rw [G.step k h,along_shift G.unit,extent_succ]
    omega

theorem finish (h : k < n) :
    along v (p k)+r k = along v (p 0)-r 0 + extent r (k+1) := by
  have := G.start h
  rw [extent_succ]
  omega

theorem horizontal (pos : 0 < n) (long : 100*Z+2*e < extent r n) : Horizontal v := by
  have a := G.fits 0 pos
  have b := G.fits (n-1) (by omega)
  have c := G.finish (k := n-1) (by omega)
  rw [Nat.sub_add_cancel pos] at c
  have u := G.unit
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  unfold Fits at a b
  rcases u with h|h|h|h
  · exact .inl h
  · exact .inr h
  all_goals rw [h] at c; simp [along] at c; omega

theorem level (a : Horizontal v) (h : k < n) : (p k).2 = (p 0).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [G.step k h]
    rcases a with u|u <;> rw [u] <;> simp [shift,ih (by omega)]

end Tangent
end SquareHP.Strip
