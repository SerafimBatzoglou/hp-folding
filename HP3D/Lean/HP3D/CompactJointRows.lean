module

public import HP3D.CompactJointPrice

/-! Recover the signed linear form of any one packed joint clearance test. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Joint

def sparse (i : ℕ) : Vector.Matrix → Dual.Form
  | [] => []
  | (l,f)::d => if f i = 0 then sparse i d else (f i,l)::sparse i d

theorem decode {z : ℕ → ℝ} {i : ℕ} {m : Vector.Matrix} {row : Dual.Form}
    (a : 0 ≤ Vector.amount z i m) (e : sparse i m = row) :
    0 ≤ Dual.amount z row := by
  rw [← e]
  suffices Dual.amount z (sparse i m) = Vector.amount z i m by rwa [this]
  clear e a
  induction m with
  | nil => rfl
  | cons r d ih =>
    obtain ⟨l,f⟩ := r
    rw [sparse,Vector.amount]
    split
    · next q => simp only [q,Int.cast_zero,zero_mul,zero_add,ih]
    rw [Dual.amount,ih]

structure Input (z : ℕ → ℝ) (a b : ℝ) : Prop where
  mass : z 0 = 1
  missed : Adjusted.Original (Local.Batch.Quotient.observe z)
  lo : a ≤ z 2
  hi : z 2 ≤ b
  v : z 4 ≤ 1/20
  v0 : 0 ≤ z 4
  left : Paired.Data z 0
  right : Paired.Data z 286

theorem input {p : ArcId → ℝ} {a b : ℝ} (h : Flow p)
    (q : Adjusted.Original (Local.Batch.Quotient.observe (col p)))
    (l : a ≤ col p 2) (u : col p 2 ≤ b) (v : col p 4 ≤ 1/20) : Input (col p) a b :=
  ⟨h.constant,q,l,u,v,(h.unit 4).1,Paired.pairedleft h,Paired.pairedright h⟩

end Joint

end
end HP3D.Profile.Compact
