module

public import HP3D.SixEmbed

/-! Combine the simultaneous assignment with the physical refunds. The error terms are independent of the chosen shifts. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows Missing
noncomputable section
namespace Prism

open FaceRows
variable {ι : Type} [Fintype ι] {t : Sample}

def amount (F : FaceRows ι t) (k : ι → ℕ) := ∑ i, (restored (F.panel i).line + k i)
def payments (F : FaceRows ι t) (p : Price) := ∑ i, income p (input (F.panel i))
def chains (F : FaceRows ι t) := ∑ i, FaceRows.bonds (F.panel i).line.word
def error (F : FaceRows ι t) (I : Finset ι) (u v r w s : ℕ) (W y z : ℤ) (δ : ℝ) :=
  let l := fun i => loss t.span s W y z (F.level i) (F.panel i).line (F.panel i).len
  (∑ i, (4 + ((r:ℝ)+w)/1000000*l i + 56*δ*(F.panel i).len)) +
    5*deficit F I s W + MaskRows.extra u v δ*MaskRows.size F

def goal (F : FaceRows ι t) (I : Finset ι) (u v r w s : ℕ) (W y z : ℤ) (δ : ℝ) :=
  payments F (Bid.six u v r w).money + chains F - error F I u v r w s W y z δ

variable {F : FaceRows ι t} {I : Finset ι} {next : ι → ι}
  {u v r w s : ℕ} {W y z : ℤ} {δ : ℝ}

def Accounted (F : FaceRows ι t) {s : ℕ} (a : ι → Fin s) (k : ι → ℕ) (g : ℝ) :=
  F.Walks a k ∧ 2*(g + charges F) ≤ 33*(MaskRows.size F:ℝ) +
    volume (deleted F a) + 2*(amount F k:ℝ)

theorem account_for (e : ∀ i ∈ I, F.level (next i)=F.level i+1)
    (p : ∀ i, Prepared (F.panel i)) (h : result F I next u v r w s W y z δ) :
    ∃ (a : ι → Fin s) (k : ι → ℕ), Accounted F a k (goal F I u v r w s W y z δ) := by
  obtain ⟨a,k,f,g⟩ := h
  have t := Missing.physical F a e p W
  refine ⟨a,k,f,?_⟩
  simp only [Accounts.totalDue,Accounts.balance,goal,payments,chains,error,charges,amount,
    sum_sub_distrib,sum_add_distrib,← mul_sum,Nat.cast_sum,Nat.cast_add,MaskRows.size] at g ⊢
  linarith only [g,t]

end Prism
end

end Tiles

end HP3D.Profile.Runs
