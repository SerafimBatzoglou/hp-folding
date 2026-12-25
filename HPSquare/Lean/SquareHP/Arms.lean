module

public import SquareHP.PageOrder

/-! An arm is a consecutive group of H sites. At each side of it is a gap
    longer than the square of the number of sites kept in all arms. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word} {n : ℕ}

structure Gap (w : Word) (size : ℕ) where
  start : ℕ
  stop : ℕ
  valid : stop < w.length
  long : size^2 < stop - start

def Gap.Contains {s : ℕ} (g : Gap w s) (t : ℕ) := g.start ≤ t ∧ t < g.stop

theorem Gap.step {s : ℕ} {g : Gap w s} {t : ℕ} (h : g.Contains t) : t+1 < w.length :=
  Nat.lt_of_le_of_lt h.2 g.valid

structure Arms (w : Word) (n : ℕ) where
  label : Idx w → Fin n
  base : Fin n → ℕ
  kept : Finset ℕ
  covers : ∀ i ∈ hs w, base (label i) ≤ i.val ∧
    ∀ t, base (label i) ≤ t → t ≤ i.val → t ∈ kept
  before : Fin n → Gap w kept.card
  afterGap : Fin n → Gap w kept.card
  brackets : ∀ r u v, (before r).Contains u → (afterGap r).Contains v →
    u ≤ v ∧ ∀ i ∈ hs w, (u < i.val ∧ i.val ≤ v ↔ label i = r)

namespace Arms
variable (A : Arms w n) (f : Fold w)

def sites := A.kept.image f.atTime

theorem escaped {F : Site → ℤ} (v : Vanish F) (s : Supported F (A.sites f))
    (g : Gap w A.kept.card) : ∃ t, g.Contains t ∧ f.lhs F t = 0 := by
  have h : (A.sites f).card ≤ A.kept.card := Finset.card_image_le
  obtain ⟨t,lt,gt,e⟩ := f.escape v s g.valid ((Nat.pow_le_pow_left h 2).trans_lt g.long)
  exact ⟨t,⟨lt,gt⟩,e⟩

theorem mem_sites {i : Idx w} (h : i ∈ hs w) : f.pos i ∈ A.sites f := by
  have a := A.covers i h
  exact Finset.mem_image.mpr ⟨i.val,a.2 _ a.1 le_rfl,f.at_index i⟩

theorem flow_eq {i : Idx w} (hi : i ∈ hs w) {x y : Site} (out : x ∉ A.sites f) :
    f.flow i.val x y = f.flow (A.base (A.label i)) x y := by
  obtain ⟨b,hsites⟩ := A.covers i hi
  let p := A.base (A.label i)
  have miss (t : ℕ) (lo : p ≤ t) (up : t ≤ i.val) : f.atTime t ≠ x :=
    fun eq => out (Finset.mem_image.mpr ⟨t,hsites t lo up,eq⟩)
  have h (k) (hk : k ∈ Finset.range (i.val-p)) :
      toll (f.atTime (p+k)) (f.atTime (p+k+1)) x y = 0 := by
    have := Finset.mem_range.mp hk
    have a := miss (p+k) (by omega) (by omega)
    have c := miss (p+k+1) (by omega) (by omega)
    simp [toll,a,c]
  have e := Finset.sum_range_add (fun t => toll (f.atTime t) (f.atTime (t+1)) x y)
    p (i.val-p)
  rw [Nat.add_sub_of_le (show p ≤ i.val from b), Finset.sum_eq_zero h, add_zero] at e
  exact e

theorem outside {i j : Idx w} (hi : i ∈ hs w) (m : j ∈ f.mates i)
    {x y : Site} (test : Adj x y) (out : x ∉ A.sites f) :
    jump (f.winding i j) x y =
    f.flow (A.base (A.label j)) x y - f.flow (A.base (A.label i)) x y := by
  have hj := (f.mem_mates.mp m).1
  have xi : f.pos i ≠ x := fun e => out (e ▸ A.mem_sites f hi)
  have xj : f.pos j ≠ x := fun e => out (e ▸ A.mem_sites f hj)
  rw [f.winding_jump m test, A.flow_eq f hi out, A.flow_eq f hj out]
  simp [toll,xi,xj]

end Arms
end SquareHP
