module

public import SquareFold.SwingCircle

/-! The two-run estimate in SLOTS, section 2. Use both mixed orders
and all four single-block comparisons on the same configuration. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP
open Sites (Board)

def allowance (W y : ℤ) :=
  let h := (W-1)/2
  max h (max (2*h-(y+1)/2) (2*(2*h-y)))

theorem ordered_bound {r s u v h : ℤ} (rs : s ≤ r) (uv : v ≤ u)
    (many : h < u+v) (a : min r (u+v) ≤ h)
    (c : min u (r+s) ≤ h) (z : min r u + min s v ≤ h) :
    r+s ≤ max h (max (2*h-(u+v+1)/2) (2*(2*h-(u+v)))) := by
  by_cases high : r+s ≤ h
  · omega
  by_cases big : u ≤ r <;> omega

theorem both_bounds {r s u v W : ℤ}
    (many : W ≤ 2*(u+v))
    (a : 2*min u (r+s) < W) (c : 2*min v (s+r) < W)
    (d : 2*min r (v+u) < W) (e : 2*min s (u+v) < W)
    (one : 2*(min u s + min r v) < W) (two : 2*(min r u + min v s) < W) :
    r+s ≤ allowance W (u+v) := by
  let h := (W-1)/2
  unfold allowance
  rcases le_total s r with rs|rs <;> rcases le_total v u with uv|uv
  · exact ordered_bound rs uv (by omega) (by omega) (by omega) (by omega)
  · rw [add_comm u v]
    exact ordered_bound rs uv (by omega) (by omega) (by omega) (by omega)
  · rw [add_comm r s]
    exact ordered_bound rs uv (by omega) (by omega) (by omega) (by omega)
  rw [add_comm u v,add_comm r s]
  exact ordered_bound rs uv (by omega) (by omega) (by omega) (by omega)

variable {w : Word} {b : Board w} {i : Bool} {T A B C D : Finset ℤ}

theorem Four.pair_bound (h : Four b i T A B C D) :
    ∃ f : Fold w, ∀ W : ℤ, paid f b.sites < W → W ≤ 2*((A.card:ℤ)+C.card) →
      (B.card:ℤ)+D.card ≤ allowance W (A.card+C.card) := by
  classical
  obtain ⟨f₀,a⟩ := h.single
  obtain ⟨f₁,d⟩ := h.rotate.single
  obtain ⟨f₂,c⟩ := h.rotate.rotate.single
  obtain ⟨f₃,e⟩ := h.rotate.rotate.rotate.single
  obtain ⟨f₄,one⟩ := h.mixed
  obtain ⟨f₅,two⟩ := h.rotate.mixed
  simp only [shift_card] at d c e two
  simp only [Nat.cast_min] at one two
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄,f₅}
  obtain ⟨f,_,best⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun W low large => ?_⟩
  have top (g : Fold w) (m : g ∈ F) : (paid g b.sites:ℤ) < W :=
    lt_of_le_of_lt (Int.ofNat_le.mpr (best g m)) low
  exact both_bounds large (a.trans_lt (top _ (by simp [F]))) (c.trans_lt (top _ (by simp [F])))
    (d.trans_lt (top _ (by simp [F]))) (e.trans_lt (top _ (by simp [F])))
    (one.trans_lt (top _ (by simp [F]))) (two.trans_lt (top _ (by simp [F])))

end SquareFold.Swing
