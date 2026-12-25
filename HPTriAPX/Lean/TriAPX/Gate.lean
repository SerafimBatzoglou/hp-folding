module
public import TriAPX.RoundDisk

/-! The attachment target is s+M in lattice coordinates. The
decoder uses center offset relative to s. Clear all denominators
with ε=m/(1000M) and δ=m/(10000M). -/
@[expose] public section
namespace TriAPX
open Finset

structure Gate (X : Finset Site) (o : Site) (M m s : ℤ) : Prop where
  horizontal : -m ≤ 1000*(o.1-s) ∧ 1000*(o.1-s-M) ≤ m
  vertical : 1000*|o.2+M| ≤ m
  inner : ∀ z, 1000*gauge (z-o) ≤ 1000*M-m → z ∈ X

def readBit (o : Site) (M s : ℤ) : Bool := decide (M < 2*(o.1-s))

namespace RoundDisk
variable {X : Finset Site} {o : Site} {M m s d : ℤ}
    (h : RoundDisk X o M d) (error : 100000000*d ≤ m)
    (band : ∀ z ∈ X, inBand M m z.2)
include h error band

theorem center_height : 10000*|o.2+M| ≤ 2*m := by
  have := h.positive
  have := h.small
  obtain ⟨l,r⟩ := poles o (r := M-10000*d) (by omega)
  have a := band _ (h.inner l)
  have b := band _ (h.inner r)
  unfold inBand at a b
  rw [abs_eq_max_neg]
  omega

theorem offsets {x : Site} (mem : x ∈ X) (nearby : 10000*gauge (x-(s+M,0)) ≤ m) :
    -2*m ≤ 10000*(o.1-s) ∧ 10000*(o.1-s-M) ≤ 4*m := by
  have y := h.center_height error band
  rw [abs_eq_max_neg] at y
  have u := mem_ball.mp (h.outer mem)
  rw [gauge_flip] at nearby
  have a := gauge_triangle (s+M,0) x o
  have c := gauge_le.mp (le_refl (gauge ((s+M,0)-o)))
  simp only [Prod.fst_sub,Prod.snd_sub] at c
  have := h.positive
  omega

theorem gate {x : Site} (mem : x ∈ X) (nearby : 10000*gauge (x-(s+M,0)) ≤ m) :
    Gate X o M m s where
  horizontal := by
    have := h.positive
    have := h.offsets error band mem nearby
    omega
  vertical := by have := h.positive; have := h.center_height error band; omega
  inner z dist := h.inner (mem_ball.mpr (by have := h.positive; omega))

end RoundDisk
end TriAPX
