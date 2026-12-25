module

public import CubicHP.Reuse

/-! Follow a plain pass to a reversal and back in the actual fold.
    The two triples on opposite sides of the word interval occupy
    adjacent lanes at the same physical level. -/
@[expose] public section
namespace CubicHP.Spell
open Fold
variable {g m B a b : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {l r : List ℕ}

def Margin (f : Fold (word g m ss)) (B a b : ℕ) :=
  ∀ i : Idx (word g m ss), a ≤ i.val → i.val ≤ b+3 → f.Ready (50*B+101) (f.pos i)

theorem Margin.safe (p : Margin f B a b) : f.Safe a b :=
  fun i u v => (p i u v).weaken

theorem At.reflection (h : At (word g m ss) a (1::r)) (role : Roles B ss)
    (p : Margin f B a (a+11)) :
    -f.axis (a+11) = f.axis a ∧
    ∃ t, Across (f.axis a) t ∧ f.lo (a+11) = f.hi a+t := by
  have s := syntax_word g m ss
  have link := h.link s p.safe
  obtain ⟨i,j,ei,ej,_,_,reading,_⟩ := h.read
  have e : f.hi a = f.pos i := f.pt_eq ei
  have d : f.lo (a+11) = f.pos j := f.pt_eq ej
  have triple := link.before.start
  rw [e] at triple
  have ready := p i (by omega) (by omega)
  obtain ⟨_,tr,t,u,eq,_⟩ :=
    (forced s reading triple ready.weaken (widths role triple ready)).2.1 rfl
  rw [← d,← e] at eq
  rw [← d] at tr
  exact ⟨link.after.stop.1.unique tr.1 s (link.r.clean.here tr.1.occ),t,u,eq⟩

theorem At.foldBack (h : At (word g m ss) a (l ++ 1::(l.reverse ++ r))) (role : Roles B ss)
    (pl : Plain l) (p : Margin f B a (a+2*span l+11)) :
    -f.axis (a+2*span l+11) = f.axis a ∧
    ∃ t, Across (f.axis a) t ∧ f.lo (a+2*span l+11) = f.hi a+t := by
  have s := syntax_word g m ss
  have forward := h.straight s pl p.safe.sub
  have turn := At.skip l h
  obtain ⟨dir,t,ht,eq⟩ := turn.reflection role (f := f) (fun i x y => p i (by omega) (by omega))
  have inside : f.Safe (a+span l+11) (a+span l+11+span l.reverse) := by
    rw [span_rev]
    exact p.safe.sub
  have rev := turn.tail.straight s pl.rev inside
  rw [show 6+5*1 = 11 by rfl,span_rev,show a+span l+11+span l = a+2*span l+11 by omega] at rev
  have path := rev.forward
  rw [show f.axis (a+span l+11) = -f.axis (a+span l) by rw [← dir,neg_neg],
    ← rev.start.front,dir,eq,back_slide,forward.stop.back_eq] at path
  have stop := forward.backward.parallel path
  refine ⟨by rw [rev.parallel,dir,forward.parallel],t,by rwa [forward.parallel] at ht,?_⟩
  rw [← rev.stop.back_eq,stop,rev.parallel,show f.axis (a+span l+11) = -f.axis (a+span l)
    by rw [← dir,neg_neg],forward.parallel,back_slide,forward.start.front]

end CubicHP.Spell
