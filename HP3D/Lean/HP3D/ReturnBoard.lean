module

public import HP3D.ReturnOffsets

/-! Sum the join guarantees without assuming different joins are independent. Include all other contacts depending on the same row shifts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


noncomputable section

variable {ι β : Type}

theorem maximize {α : Type} [Fintype α] [Nonempty α] (u : α → ℝ) :
    ∃ x, expect u ≤ u x := by
  obtain ⟨x,_,e⟩ := exists_max_image univ u univ_nonempty
  exact ⟨x,(expect.mono (g:=fun _ => u x) fun i => e i (mem_univ _)).trans
    (expect.const _).le⟩

structure Join (ι β : Type) where
  source : Probe.Source ι β
  k : ℕ
  nonempty : 0 < k
  plus : Bool
  hh : Bool

def Join.cash (j : Join ι β) := j.source.value (payment j.k j.plus j.hh)

variable [DecidableEq ι] [Fintype ι] [Fintype β] [Nonempty β]

theorem simultaneous {α : Type} (s : Finset α) (J : α → Join ι β)
    {lo v w : ℕ} (a : (lo,v,w) ∈ menu) {δ : ℝ} (e : 0 ≤ δ)
    (r : ∀ j ∈ s, (J j).source.Ready lo δ)
    (additional : (ι → β) → ℝ) :
    ∃ x : ι → β, expect additional +
        ((v:ℝ)*(∑ j ∈ s, ((J j).k : ℝ)) + w*(∑ j ∈ s, ((J j).hh.toNat : ℝ)))/1000000 ≤
      additional x + (∑ j ∈ s, (J j).cash x) + 56*δ*(∑ j ∈ s, ((J j).k : ℝ)) := by
  have t := sum_le_sum (s:=s) fun j hj =>
    (J j).source.bound a e (r j hj) _ (J j).nonempty (J j).plus (J j).hh
  obtain ⟨x,d⟩ := maximize (fun x => additional x + ∑ j ∈ s, (J j).cash x)
  rw [expect.add,expect.sum s (fun j => (J j).cash)] at d
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,← mul_sum] at t
  unfold Join.cash at d ⊢
  exact ⟨x,by linarith only [d,t]⟩

end

end HP3D.Profile.Runs.Returns
