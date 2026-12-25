module

public import CubicHP.Reflect

/-! The two outer passes are transverse translates of the return
    with opposite word orientation. Positions use middle H sites. -/
@[expose] public section
namespace CubicHP
namespace Fold
variable {w : Word} {f : Fold w} {a b : ℕ}

theorem hi_mid (f : Fold w) (a : ℕ) : f.hi a = f.pt (a+2) + f.axis a := by
  rw [axis]
  abel

theorem Pose.lo_mid (p : f.Pose a) : f.lo a = f.pt (a+2) + -f.axis a := by
  rw [← p.back_eq,back,f.hi_mid]
  abel

def Wing (f : Fold w) (a b : ℕ) :=
  f.axis a = -f.axis b ∧
  ∃ t, Across (f.axis a) t ∧ f.pt (a+2) = f.pt (b+2) + t

theorem Wing.symm (p : f.Wing a b) : f.Wing b a := by
  obtain ⟨e,t,tr,h⟩ := p
  rw [e] at tr
  refine ⟨by rw [e,neg_neg],-t,?_,by rw [h,add_neg_cancel_right]⟩
  simpa only [neg_neg] using tr.neg.flip

theorem wing_of_tip (p : f.Pose b) (dir : -f.axis b = f.axis a)
    {t : Site} (tr : Across (f.axis a) t) (hit : f.lo b = f.hi a+t) :
    f.Wing a b := by
  rw [p.lo_mid,dir,f.hi_mid,add_right_comm _ (f.axis a) t] at hit
  exact ⟨dir.symm,-t,tr.flip,by rw [add_right_cancel hit,add_neg_cancel_right]⟩

end Fold
namespace Spell
open Fold
variable {g m B a b : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {l r v : List ℕ}

theorem At.wing (h : At (word g m ss) a (l ++ 1::(l.reverse ++ r))) (role : Roles B ss)
    (pl : Plain l) (eq : b = a+2*span l+11) (p : Margin f B a b) :
    f.Wing a b := by
  subst b
  obtain ⟨dir,t,tr,hit⟩ := h.foldBack role pl p
  have step := At.skip l.reverse (At.skip l h).tail
  rw [span_rev,show a+span l+(6+5*1)+span l = a+2*span l+11 by omega] at step
  exact wing_of_tip (step.pose (syntax_word ..) p.safe.sub) dir tr hit

theorem At.wings (h : At (word g m ss) a (passes (l++r) ++ v)) (role : Roles B ss)
    (hl : Plain l) (hr : Plain r)
    (p : Margin f B a (a+3*span (l++r)+22)) :
    f.Wing (a+span l) (a+span l+2*span r+11) ∧
    f.Wing (a+2*span (l++r)+22+span l) (a+span l+2*span r+11) := by
  have start : At (word g m ss) a
      (l ++ (r ++ 1::(r.reverse ++ (l.reverse ++ 1::(l ++ (r ++ v)))))) := by
    simpa only [passes,List.reverse_append,List.append_assoc,List.cons_append,List.nil_append] using h
  have first := At.skip l start
  have mid := At.skip r.reverse (At.skip r first).tail
  rw [span_rev,show a+span l+span r+(6+5*1)+span r = a+span l+2*span r+11 by omega] at mid
  rw [span_append] at p
  refine ⟨first.wing role hr rfl (fun i x y => p i (by omega) (by omega)),Wing.symm ?_⟩
  rw [span_append]
  have u := hl.rev
  exact At.wing (l := l.reverse) (r := r++v) (by rw [List.reverse_reverse]; exact mid)
    role u (by rw [span_rev]; omega) (fun i x y => p i (by omega) (by omega))

end Spell
end CubicHP
