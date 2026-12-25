module

public import HP3D.SkewBridge

/-! The eight spare slots at either outer end cost only a constant times one slot. Account for them before returning to the common sample scaling. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {t : Sample} {n B M P W w s : ℕ} {p V δ : ℝ} {x y b : Gaps} {f : Bool}
  {F : Fin n → List Bool}

def factor (V : ℝ) := 200+16*|V|

theorem Scale.finite (g : Scale t n B M P W w s V p δ) :
    2*(t.n*(M:ℝ)*(V-δ)) ≤ HP3D.value t.n t.block + factor V * Sweep.noise t.n P B δ := by
  obtain ⟨x,y,k,r,e,l,q⟩ := Sweep.pieces g.long
  obtain ⟨F,h⟩ := g.setup q
  obtain ⟨G,c⟩ := g.setup l
  let _ : NeZero s := ⟨g.shifts.ne'⟩
  obtain ⟨a,b,z⟩ := joint h.ready c.ready g.room g.prob g.pos.le
  have j := Nat.cast_le (α:=ℝ) |>.mpr (g.bridge h c e a b)
  push_cast at j
  have o : (t.n:ℝ)=n+8 := by exact_mod_cast g.spare
  have u : (B:ℝ)=M+2*(P:ℝ) := by exact_mod_cast g.layout.symm
  have y' : (n:ℝ) ≤ B := Nat.cast_le.mpr g.room.count
  have x' : (M:ℝ)*V ≤ B*|V| := by
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self V) (Nat.cast_nonneg (α:=ℝ) M),
      mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ B by exact_mod_cast
        (show M ≤ B by have := g.layout; omega)) (abs_nonneg V)]
  have := g.pos
  have m : 0 ≤ δ*(n:ℝ)*B := by positivity
  have α : (t.n:ℝ)*B=n*(M:ℝ)+2*n*P+8*B := by rw [o]; nlinarith only [congrArg ((n:ℝ)*·) u]
  have yy : (B:ℝ) ≤ Sweep.noise t.n P B δ := by
    unfold Sweep.noise
    linarith only [show 0 ≤ (t.n:ℝ)*P by positivity,show 0 ≤ δ*t.n*B by positivity]
  have β : Sweep.noise n P B δ ≤ Sweep.noise t.n P B δ := by
    unfold Sweep.noise
    rw [o]
    linarith only [Nat.cast_nonneg (α:=ℝ) P,show 0 ≤ δ*B by positivity]
  have γ : 2*(n*(M:ℝ)*(V-δ)) ≤ HP3D.value t.n t.block + 200*Sweep.noise n P B δ := by
    unfold Sweep.noise at z ⊢
    linarith only [z,j,α,h.bill,c.bill,y',m,show 0 ≤ (n:ℝ)*P by positivity,
      Nat.cast_nonneg (α:=ℝ) B]
  unfold factor
  have eq : 2*(t.n*(M:ℝ)*(V-δ)) = 2*(n*(M:ℝ)*(V-δ))+16*M*(V-δ) := by rw [o]; ring
  linarith only [eq,γ,β,x',mul_le_mul_of_nonneg_right yy (abs_nonneg V),
    show 0 ≤ (M:ℝ)*δ by positivity]

end

end HP3D.Profile.Runs.Skew
