module

public import HP3D.SkewFinite

/-! Round the nominal width and check that the two diagonal rows fit with their shifts and all exterior margins. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {χ δ : ℝ} {B M d : ℕ}

theorem rounding (p : 0 ≤ χ) (a : 0 < δ) (l : M ≤ B) (e : d=⌊δ*B⌋₊)
    {x : ℕ} (g : |(x:ℝ)-M*χ| ≤ δ/2*M) :
    ⌊M*χ⌋₊ ≤ x+d+1 ∧ x ≤ ⌊M*χ⌋₊+d+2 := by
  have i := Nat.floor_le (show 0 ≤ (M:ℝ)*χ by positivity)
  have j := Nat.lt_floor_add_one ((M:ℝ)*χ)
  have k := Nat.lt_floor_add_one (δ*B)
  rw [← e] at k
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr l) a.le
  have u := abs_le.mp g
  have r : (⌊M*χ⌋₊:ℝ) ≤ x+d+1 := by linarith only [u.1,i,k,v,show 0 ≤ δ*M by positivity]
  have s : (x:ℝ) ≤ ⌊M*χ⌋₊+d+2 := by linarith only [u.2,j,k,v,show 0 ≤ δ*M by positivity]
  exact ⟨by exact_mod_cast r,by exact_mod_cast s⟩

theorem dimensions {t : Sample} (a : 0 < δ) (b : δ ≤ 1/1000) (c : δ ≤ χ/100)
    (h : 1000 ≤ t.n) (k : 40000 ≤ δ*t.n)
    (v : ∀ i n, i+n ≤ t.len → t.span ≤ n →
      |(cols (t.partWord i n):ℝ)-n*χ| ≤ δ/2*n) :
    ∃ n M P W w s, 100 ≤ n ∧ t.n=n+8 ∧ M+2*P=t.width ∧ t.span ≤ M ∧
      Room n t.width P W w s ∧ 0 < s ∧ s+30 ≤ P ∧ 0 < W ∧
      40000 ≤ δ*s ∧ t.span+9 ≤ s ∧ (P:ℝ) ≤ 10*δ*t.width ∧
      ∀ i, i+M ≤ t.len → W ≤ cols (t.partWord i M) ∧
        cols (t.partWord i M)+s+20 ≤ 2*w := by
  let d := ⌊δ*t.width⌋₊
  let M := t.width-20*d
  let H := ⌊(M:ℝ)*χ⌋₊
  let s := 2*t.span
  obtain ⟨l,q,r⟩ := Sweep.reserve (d:=d) (by linarith only [k] : 10 ≤ δ*t.n) a b t.width_span rfl
  have y : t.n ≤ t.span := Nat.le_mul_of_pos_right _ t.mpos
  have e : M+2*(10*d)=t.width := by unfold M; omega
  have pos : 0 < χ := by linarith only [a,c]
  have j : 3*d ≤ H := Depth.center r c pos (by omega)
  have m : t.span ≤ M := by omega
  have big : 40000 ≤ δ*s :=
    k.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold s; omega)) a.le)
  have z : 0+M ≤ t.len := by
    have := Nat.le_mul_of_pos_left t.width t.pos
    have := Sweep.length_eq t
    omega
  have d₀ := rounding pos.le a (by omega : M ≤ t.width) (rfl : d=⌊δ*t.width⌋₊) (v _ _ z m)
  have u := cols_le (t.partWord 0 M)
  rw [t.size_part z] at u
  have a₀ : H ≤ M+d+2 := by unfold H; omega
  have a₁ : s+30 ≤ d := by unfold s; omega
  refine ⟨t.n-8,M,10*d,H-2*d,(H+5*d)/2,s,by omega,by omega,e,m,
    ⟨by omega,by omega,by omega,by omega,by omega⟩,by unfold s; omega,by omega,by omega,big,
    by unfold s; omega,?_,?_⟩
  · push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left r (by norm_num)
  intro i g
  have d₁ := rounding pos.le a (by omega : M ≤ t.width) (rfl : d=⌊δ*t.width⌋₊) (v _ _ g m)
  unfold H at *
  omega

end

end HP3D.Profile.Runs.Skew
