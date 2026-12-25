module

public import SquareHP.StraightCount

/-! Extend both ends, including A sites of arbitrary contact degree. No
    straightness assumption is needed at either of the new endpoints. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {c : f.graph.ConnectedComponent}

theorem diff_two {i j k : HPos B.schedule.tape.word}
    (a : f.graph.Adj i j) (b : f.graph.Adj j k)
    (sw : (!f.page i.val j.val) = f.page j.val k.val) : B.arm i ≠ B.arm k := by
  intro eq
  have h := B.arms.contact f j.property
    (show k.val ∈ f.mates j.val from b)
  unfold arm at eq
  rw [← eq] at h
  rw [f.page_swap B.tailed i.property a] at sw
  have g := B.arms.common_page f B.tailed (B.across f _ _ a.symm)
    (B.arms.contact f j.property a.symm) h
  rw [g] at sw
  exact (Bool.not_eq_self _).mp sw

namespace Spine
variable (C : B.Spine f c)

def Straight := ∀ e, ¬ C.Bent e

noncomputable def site (t : ℕ) : HPos B.schedule.tape.word :=
  if t = 0 then C.extra false else if t = 20 then C.extra true else C.v (t-1)

theorem inner {t : ℕ} (ht : t ≤ 18) : C.site (t+1) = C.v t := by
  rw [site,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

theorem tip (e : Bool) : C.site (if e then 20 else 0) = C.extra e := by
  cases e <;> simp [site]

theorem site_comp (t : ℕ) (ht : t ≤ 20) : f.graph.connectedComponentMk (C.site t) = c := by
  unfold site
  split
  · exact C.extra_comp false
  split
  · exact C.extra_comp true
  · exact C.seg.comp _ (by omega)

theorem site_step (t : ℕ) (ht : t < 20) : f.graph.Adj (C.site t) (C.site (t+1)) := by
  by_cases a : t = 0
  · subst t
    exact (C.edge false).symm
  by_cases b : t = 19
  · subst t
    exact C.edge true
  rw [C.inner (by omega), show C.site t = C.v (t-1) by
    rw [site,ite_eq_right a,ite_eq_right (by omega)]]
  exact (show t-1+1 = t by omega) ▸ C.seg.step (t-1) (by omega)

theorem site_switch (ok : C.Straight) (t : ℕ) (ht : t < 19) :
    (!f.page (C.site t).val (C.site (t+1)).val) =
      f.page (C.site (t+1)).val (C.site (t+2)).val := by
  by_cases a : t = 0
  · subst t
    rw [f.page_swap B.tailed (C.site 0).property (C.site_step 0 (by decide))]
    apply Bool.not_eq_eq_eq_not.mpr
    exact Bool.eq_not_of_ne (ok false)
  by_cases b : t = 18
  · subst t
    rw [f.page_swap B.tailed (C.site 18).property (C.site_step 18 (by decide))]
    exact (Bool.eq_not_of_ne (ok true)).symm
  rw [C.inner (t := t+1) (by omega),C.inner (by omega),show C.site t = C.v (t-1) by
    rw [site,ite_eq_right a,ite_eq_right (by omega)]]
  have e := C.seg.flip (t-1) (by omega)
  rw [show t-1+1 = t by omega,show t-1+2 = t+1 by omega] at e
  exact e

theorem site_diff (ok : C.Straight) {t : ℕ} (ht : t < 19) :
    B.arm (C.site t) ≠ B.arm (C.site (t+2)) :=
  diff_two (B := B) (C.site_step t (by omega)) (C.site_step (t+1) (by omega)) (C.site_switch ok t ht)

theorem consecutive (ok : C.Straight) (t : ℕ) (ht : t < 18) :
    B.lineNo (C.site t) < B.lineNo (C.site (t+2)) ↔
    B.lineNo (C.site (t+1)) < B.lineNo (C.site (t+3)) := by
  have p := C.site_switch ok t (by omega)
  have q := C.site_switch ok (t+1) (by omega)
  apply B.page_rows f (C.site_step t (by omega)) (C.site_step (t+2) (by omega))
  · rw [← q,← p,Bool.not_not]
  · have a := B.opposite_adj f _ _ (C.site_step t (by omega))
    have b := B.opposite_adj f _ _ (C.site_step (t+1) (by omega))
    unfold opposite at a b
    rw [show t+1+1 = t+2 from rfl] at b
    omega
  · exact C.site_diff ok (by omega)
  · exact C.site_diff ok (by omega)

end Spine
end SquareHP.Rails.Size.Program
