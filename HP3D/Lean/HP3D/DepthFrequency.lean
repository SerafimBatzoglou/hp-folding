module

public import HP3D.DepthOrient

/-! Convert regularity in gap coordinates into a lower probability in every long shift window, with no assumption on maximal run length. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Posts
noncomputable section

theorem convert_bound {u v y s P δ : ℝ} (d : 0 < δ) (e : δ ≤ 1) (l : 40000 ≤ δ*s)
    (t : 0 ≤ s) (a : 0 ≤ P) (b : P ≤ 1) (f : s ≤ u+6146) (g : u ≤ s+6147)
    (h : |u-v| ≤ δ*v/8) (m : v*P ≤ y+10364+δ*v/8) : s*P ≤ y+δ*s := by
  have c : 0 ≤ v := by
    have r := (abs_nonneg _).trans h
    by_contra! z
    linarith only [r,mul_neg_of_pos_of_neg d z]
  have j := abs_le.mp h
  have q : v ≤ 2*s := by
    linarith only [g,j.1,mul_le_mul_of_nonneg_right e c,mul_le_mul_of_nonneg_right e t,l]
  have w : s ≤ v+(δ*v/8+6146) := by linarith only [f,j.2]
  have z := mul_le_mul_of_nonneg_right w a
  have r := mul_le_mul_of_nonneg_left b (show 0 ≤ δ*v/8+6146 by positivity)
  linarith only [m,z,r,l,mul_le_mul_of_nonneg_left q d.le]

def Frequent (k : ℕ) (p : ℕ → ℝ) (δ : ℝ) (s : ℕ) (l : List Post) :=
  ∀ x, x+s ≤ l.length → ∀ i ≤ k, s*p i ≤ countAt l x s i+δ*s

variable {L : Limit} {j s m : ℕ} {χ δ : ℝ} {p : ℕ → ℝ} {a : Gaps}

theorem Rates.frequent (h : Rates L j χ p) (d : 0 < δ) (e : δ ≤ 1)
    (g : Accurate j χ p (δ*χ/8) m a) (l : 40000 ≤ δ*s) (u : m+6147 ≤ s) :
    Frequent (key j).k p δ s (stream j a) := by
  intro x y r w
  obtain ⟨i,n,b,q,f,c,o⟩ := window j a y
  have split : a = a.take i++segment a i n++a.drop (i+n) := by
    rw [show a.take i++segment a i n=a.take (i+n) from List.take_add.symm,
      List.take_append_drop]
  have z := size b
  obtain ⟨v,t⟩ := g _ _ _ split (by omega)
  specialize t r w
  rw [z] at v t
  have m' := (abs_le.mp t).1
  have r' := Nat.cast_le (α:=ℝ) |>.mpr (o r)
  push_cast at r'
  exact convert_bound (u:=(stream j (segment a i n)).length) (v:=n*χ)
    d e l (by positivity) (h.prob r).1 (h.prob r).2 (by exact_mod_cast f)
    (by exact_mod_cast c) (by convert v using 1; ring) (by linarith only [m',r'])

end

end HP3D.Profile.Runs.Depth
