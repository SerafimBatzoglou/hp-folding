module

public import HP3D.SixInvoice

/-! Pay the balance on a face with one simultaneous family of shifted walks. An arbitrary additional objective can include all inter-row contacts. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows Parse
noncomputable section
namespace Accounts

variable {ι : Type} [Fintype ι] {t : Sample} {F : FaceRows ι t}
  {r w s : ℕ} {W y z : ℤ} {δ : ℝ}

def totalDue (F : FaceRows ι t) (u v r w s : ℕ) (W y z : ℤ) (δ : ℝ) :=
  ∑ i, balance u v r w s W y z (F.level i) δ (F.panel i)

def totalReserve (F : FaceRows ι t) (u v : ℕ) :=
  ∑ i, reserve u v (F.panel i).line.chunks

theorem pay [DecidableEq ι] [NeZero s] (reg : ∀ i, Prepared (F.panel i))
    (rect : F.Rectangle W y z) (big : 2*t.span ≤ s) (d : 0 ≤ δ)
    (prices : BoardBound t r w δ) (u v : ℕ) (other : (ι → Fin s) → ℝ) :
    ∃ (a : ι → Fin s) (cash : ι → ℕ), F.Walks a cash ∧
      totalDue F u v r w s W y z δ + expect other ≤
        totalReserve F u v + other a + ∑ i, (cash i:ℝ) := by
  let g := fun i => band s W y z (F.level i)
  have regulars : ∀ i, regular (F.panel i).line :=
    fun i => Parse.valid (reg i).done.1 (reg i).done.2.1
  obtain ⟨a,k,h,q⟩ := F.choose_shifts g regulars (rect.tests s) big prices other
  have e : totalDue F u v r w s W y z δ ≤
      totalReserve F u v + ∑ i, fee r w δ (g i) (F.panel i) := by
    rw [totalReserve,← sum_add_distrib]
    exact sum_le_sum fun i _ => invoice (reg i) (rect.start i) u v r w s W y z _ d
  refine ⟨a,k,h,?_⟩
  simp only [fee,sum_sub_distrib,div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum] at e
  simp only [demand,Nat.cast_sum] at q
  linarith only [e,q]

end Accounts
end

end Tiles

end HP3D.Profile.Runs
