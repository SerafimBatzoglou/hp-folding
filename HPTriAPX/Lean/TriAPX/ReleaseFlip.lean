module
public import TriAPX.ThinDisk

/-! Turn a release through 180 degrees and read it backwards.
The terminal positions and the time are unchanged. -/
@[expose] public section
namespace TriAPX.Thin.Fit
variable {e H W len : ℤ} (F : Fit e H W len)

theorem invert (x y : Site) (h : Adj x y) : Adj (-x) (-y) := by
  rw [Adj,neg_sub_neg]
  exact h.symm

def down := F.path.reverse.placed Neg.neg neg_injective invert

theorem same : F.down.start = (-e,0) ∧ F.down.finish = (e,0) ∧ F.down.len = len := by
  change -F.path.reverse.start = _ ∧ -F.path.reverse.finish = _ ∧ F.path.len = _
  rw [Route.reverse_start,Route.reverse_finish,F.first,F.last,F.length]
  simp

theorem below {z : Site} (m : F.down.visits z) :
    -e-W ≤ z.1 ∧ z.1 ≤ e+1 ∧ -H ≤ z.2 ∧ z.2 ≤ 0 ∧ (z.2 = 0 → z.1 = -e ∨ z.1 = e) := by
  have h : F.path.reverse.visits (-z) := by
    obtain ⟨i,l,r,eq⟩ := m
    change -F.path.reverse.atTime i = z at eq
    exact ⟨i,l,r,by rw [← eq,neg_neg]⟩
  have g := F.sites (-z) ((F.path.reverse_visits _).mp h)
  simp only [Prod.fst_neg,Prod.snd_neg] at g
  omega

end TriAPX.Thin.Fit
