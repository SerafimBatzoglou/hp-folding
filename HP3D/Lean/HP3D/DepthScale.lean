module

public import HP3D.DepthSample

/-! One scale fits all oriented panels and their shifts. The trim also covers fixed-size adapters from the row ends to the standard pads. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse

structure Scale (t : Sample) (j : ℕ) (χ V : ℝ) (p : ℕ → ℝ) (δ : ℝ)
    (B M P W w s : ℕ) : Prop where
  high : 100 ≤ t.n
  depth : (key j).k ≤ 20
  layout : M+2*P=B
  long : t.span ≤ M
  shifts : 0 < s
  room : W+s ≤ w
  positive : 0 < W
  budget : w+t.n+100 ≤ W+P
  active : ∀ i, i+M ≤ t.len → ∀ f,
    ∃ r : Panel j χ V p δ s (orient f (t.partWord i M)),
      W ≤ r.row.len ∧ r.row.len+s ≤ w

variable {L : Limit} {j : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}

theorem center {B d M : ℕ} (r : (d:ℝ) ≤ δ*B) (b : δ ≤ χ/100) (a : 0 < χ)
    (e : B ≤ 2*M) : 3*d ≤ ⌊M*χ⌋₊ := by
  apply Nat.le_floor
  push_cast
  have y : (B:ℝ) ≤ 2*M := by exact_mod_cast e
  linarith only [r,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) B),
    mul_le_mul_of_nonneg_left y a.le,show 0 ≤ M*χ by positivity]

theorem Rates.scales (h : Rates L j χ p) (hj : j < 12)
    (v : Regular L (income (Bid.variableDepth j).money) V)
    (a : 0 < δ) (b : δ ≤ 1/1000) (c : δ ≤ χ/100) :
    ∀ᶠ t in L.net, 10 ≤ δ*t.n ∧
      ∃ M P W w s, Scale t j χ V p δ t.width M P W w s ∧ (P:ℝ) ≤ 10*δ*t.width := by
  have g := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp L.grows
  filter_upwards [h.quality hj v a,tendsto_atTop.mp L.grows 10000,
    tendsto_atTop.mp g (40000/δ)] with t u n z
  have k : 40000 ≤ δ*t.n := by rw [mul_comm,← div_le_iff₀ a]; exact z
  let d := ⌊δ*t.width⌋₊
  let M := t.width-20*d
  let H := ⌊(M:ℝ)*χ⌋₊
  let s := 2*t.span
  obtain ⟨l,q,r⟩ := Sweep.reserve (d:=d) (by linarith only [k] : 10 ≤ δ*t.n) a b t.width_span rfl
  have y : t.n ≤ t.span := Nat.le_mul_of_pos_right _ t.mpos
  have l' : 980*d ≤ M := by unfold M; omega
  have e : M+2*(10*d)=t.width := by unfold M; omega
  have j' : 3*d ≤ H := center r c h.pos (by omega)
  have long : t.span ≤ M := by omega
  have sh : t.span+6147 ≤ s ∧ s+2 ≤ 2*d := by unfold s; omega
  have big : 40000 ≤ δ*s :=
    k.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) a.le)
  refine ⟨by linarith only [k],M,10*d,H-2*d,H+4*d,s,⟨by omega,(Key.data (member j)).2.1,
    e,long,by omega,by omega,by omega,by omega,?_⟩,?_⟩
  · intro i f rev
    have good := u i M f long rev
    have size : (orient rev (t.partWord i M)).length=M := by
      cases rev <;> simp [orient,t.size_part f]
    have w := good.1
    rw [size] at w
    have low : H-2*d ≤ (stream j (orient rev (t.partWord i M))).length ∧
        (stream j (orient rev (t.partWord i M))).length+s ≤ H+4*d := by
      have pos : 0 ≤ χ := h.pos.le
      have i₀ := Nat.floor_le (show 0 ≤ (M:ℝ)*χ by positivity)
      have i₁ := Nat.lt_floor_add_one ((M:ℝ)*χ)
      have i₂ := Nat.lt_floor_add_one (δ*t.width)
      change (H:ℝ) ≤ _ at i₀
      change _ < (H:ℝ)+1 at i₁
      change _ < (d:ℝ)+1 at i₂
      have v' := mul_le_mul_of_nonneg_left (show (M:ℝ) ≤ t.width by
        exact_mod_cast (show M ≤ t.width by omega)) a.le
      obtain ⟨r₀,r₁⟩ := abs_le.mp w
      generalize (stream j (orient rev (t.partWord i M))).length=X at *
      have p₀ : (H:ℝ) < X+d+1 := by linarith only [r₀,i₀,i₂,v']
      have p₁ : (X:ℝ) < H+d+2 := by linarith only [r₁,i₁,i₂,v']
      have : H < X+d+1 := by exact_mod_cast p₀
      have : X < H+d+2 := by exact_mod_cast p₁
      omega
    obtain ⟨p'⟩ := h.panel hj good a (by linarith only [b]) big sh.1 (by omega)
    exact ⟨p',by rw [p'.ready.width]; exact low⟩
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

end

end HP3D.Profile.Runs.Depth
