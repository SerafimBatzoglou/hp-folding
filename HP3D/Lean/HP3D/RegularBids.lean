module

public import HP3D.RegularPrices

/-! One rate for both whole samples and every long subinterval, including the prices used by all five types of physical bid. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def income (p : Price) (a : Gaps) :=
  p .gap * positives a +
  p .plain * ((sizes 1 a).countP nonsingle - (requests true (sizes 1 a):ℝ)) +
  p .streak * requests true (sizes 1 a) + total (sizes 1 a) p

variable {L : Limit} {p : Price} {v : ℝ}

theorem regular_pay (L : Limit) (h : Continues p) :
    ∃ v, Regular L (income p) v ∧ Pays L p v := by
  obtain ⟨u,t⟩ := regular_total L h
  have g := (regular_gaps L).mul (p .gap)
  have r := ((regular_groups L).sub (regular_requests L)).mul (p .plain)
  have f := (regular_requests L).mul (p .streak)
  refine ⟨_,((g.add r).add f).add t,?_⟩
  unfold Pays cost list
  simp only [mul_comm (p .gap),mul_comm (p .plain),mul_comm (p .streak)]
  exact tendsto_const_nhds.add t.limit

theorem Pays.income_regular (hp : Pays L p v) (h : Continues p) :
    Regular L (income p) v := by
  obtain ⟨_,u,w⟩ := regular_pay L h
  rw [hp.same w]
  exact u

theorem earns_iff (b : Bid) : Earns L b.money ↔
    ∀ δ : ℝ, 0 < δ → ∀ᶠ t in L.net, income b.money t.block ≤ (L.Q + δ) * t.len := by
  obtain ⟨v,a,q⟩ := regular_pay L b.form.continues
  have e : Tendsto (fun t => income b.money t.block / t.len) L.net (𝓝 v) := a.limit
  constructor
  · rintro ⟨y,u,w⟩ δ h
    have g : v < L.Q + δ := (le_trans (q.same u).le w).trans_lt (lt_add_of_pos_right _ h)
    filter_upwards [e.eventually (gt_mem_nhds g)] with t x
    exact (div_lt_iff₀ t.len_pos).mp x |>.le
  intro h
  refine ⟨v,q,?_⟩
  by_contra! c
  obtain ⟨z,i,j⟩ := exists_between c
  obtain ⟨t,d,m⟩ := ((h (z-L.Q) (sub_pos.mpr i)).and
    (e.eventually (lt_mem_nhds j))).exists
  rw [add_sub_cancel] at d
  exact (not_lt_of_ge d) ((lt_div_iff₀ t.len_pos).mp m)

def countAll (a : Gaps) := total (sizes 1 a) full
def countBlocked (a : Gaps) := total (sizes 1 a) blocked

theorem regular_supply {χ C : ℝ} (s : Supply L χ C) :
    Regular L countAll χ ∧ Regular L countBlocked C := by
  have a : income full = countAll := by funext x; simp [income,countAll,full,inside]
  have b : income blocked = countBlocked := by
    funext x; simp [income,countBlocked,blocked,inside]
  rw [← a,← b]
  exact ⟨s.all.income_regular full_continues,s.cut.income_regular blocked_continues⟩

end
end HP3D.Profile.Runs
