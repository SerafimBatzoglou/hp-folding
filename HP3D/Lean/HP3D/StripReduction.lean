module

public import HP3D.StripPrice

/-! A finite integer obligation for each remaining bid. Its proof would discharge all the physical hypotheses of the run comparison. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Kind

def demand (k : Kind) (a : Gaps) :=
  (k.base+200)*a.length + k.extra a

def discount (k : Kind) (a : Gaps) :=
  (k.gap+200)*positives a + k.change*(sizes 1 a).countP nonsingle

def Coverage (k : Kind) :=
  ∃ D C : ℕ, ∀ a : Gaps, ∃ v, Ticket.Offered D a v ∧
    k.demand a ≤ 100*v+k.discount a+C

variable {k : Kind}

theorem finite (a : Gaps) {v N D C : ℕ} (h : Ticket.Offered D a v) (e : D ≤ N)
    (g : k.demand a ≤ 100*v+k.discount a+C) :
    income k.bid.money a ≤ HP3D.value N a + (2226+212*(D:ℝ)+C) := by
  have f : (k.demand a:ℝ) ≤ 100*(v:ℝ)+k.discount a+C := by exact_mod_cast g
  have o : (v:ℝ)+2*positives a ≤ 2*(HP3D.value N a:ℝ)+2*a.length+2226+212*D := by
    exact_mod_cast h.bound e
  unfold demand discount at f
  push_cast at f
  linarith only [f,o,k.money a,Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) C]

theorem Coverage.earns (h : k.Coverage) (L : Limit) : Earns L k.bid.money := by
  obtain ⟨D,C,s⟩ := h
  obtain ⟨V,p,y⟩ := regular_pay (p:=k.bid.money) L k.bid.form.continues
  let K : ℝ := 2226+212*(D:ℝ)+C
  have u := L.score_tends.add (L.ends.const_mul K)
  rw [mul_zero,add_zero] at u
  refine ⟨V,y,le_of_tendsto_of_tendsto p.limit u ?_⟩
  filter_upwards [tendsto_atTop.mp L.grows D] with t b
  obtain ⟨v,x,r⟩ := s t.block
  change income k.bid.money t.block / t.len ≤
    (HP3D.value t.n t.block:ℝ)/t.len + K*(1/t.len)
  rw [← mul_div_assoc,mul_one,← add_div]
  exact div_le_div_of_nonneg_right (finite _ x b r) t.len_pos.le

theorem physical (x : Coverage .steep) (y : Coverage .plain) (L : Limit) :
    Physical menu L := Skew.remaining (x.earns L) (y.earns L)

theorem comparison (x : Coverage .steep) (y : Coverage .plain) :
    Compact.Layouts indices ∧ Compact.Extra :=
  ⟨layouts (physical x y),Runs.extra (physical x y)⟩

end Kind
end

end HP3D.Profile.Runs.Strip
