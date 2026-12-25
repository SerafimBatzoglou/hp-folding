module

public import SquareHP.WellData

/-! Resolve an arbitrary token hit, allowing both possible orders of
    the three wells and either tip of the token. -/
@[expose] public section
namespace SquareHP.Strip.Diagram.Valid
variable {ι : Type} [LinearOrder ι] {X : Diagram ι}
  (G : X.Valid) {k i : ι} (m : k ∈ X.F) (h : k ∉ X.D)
  (u : i ∈ X.T ∪ X.C) (t : i ∈ X.T) (w : i ∉ X.D)
  (hit : (X.span i).Hit (X.span k) X.a)
include G

include u m in
theorem other : i ≠ k := fun e => Finset.disjoint_left.mp G.apart u (e.symm ▸ m)

theorem margin : 0 < X.a ∧ X.a ≤ X.Z ∧ 0 < X.Z := by
  have := G.pos
  have := G.large
  have := G.tiny
  omega

include m h w hit

include u in
theorem interior : (X.span i).Within (X.core k) X.a := by
  have f := G.shape k m h
  have e := G.margin
  have a := G.smalls.wide i u w
  have := G.pos
  have block (b) : ¬(X.span i).Overlap (X.endBar k b) X.a := by
    have d := f.terminal b
    exact G.packed.barrier (G.smalls.sub u) w (G.frames.sub m) h (G.other m u)
      (G.smalls.cover i u w) d.used G.pos G.small G.large (G.frames.tall k m h)
      d.level (.inl ⟨G.smalls.size i u w,d.size⟩)
  have := (f.terminal false).length
  have := (f.terminal true).length
  have := hit.inside_terminals f.left f.right (by omega) (by omega) (by omega)
    (block false) (block true)
  unfold Section.Within
  rw [f.start,f.stop]
  omega

include t

theorem choose_slot : ∃ j ∈ X.triple k, (X.span i).Within (X.well k j) X.a := by
  have f := G.shape k m h
  have z := Finset.mem_union_left X.C t
  have e := G.margin
  have a := G.smalls.wide i z w
  have := G.pos
  have block (b) : ¬(X.span i).Overlap (X.divider k b) X.a := by
    have d := f.middle b
    exact G.packed.barrier (G.smalls.sub z) w (G.frames.sub m) h (G.other m z)
      (G.smalls.cover i z w) d.used G.pos G.small G.large (G.frames.tall k m h)
      d.level (.inr ⟨(G.token i t w).size,d.size⟩)
  obtain ⟨x,y,j,H,P⟩ := f.order
  rcases P.slot (G.interior m h z w hit) (by omega) (block false) (block true) with b|b|b
  · exact ⟨x,by simp [H],b⟩
  · exact ⟨y,by simp [H],b⟩
  · exact ⟨j,by simp [H],b⟩

theorem resolve : i ∈ X.triple k ∧ (X.tip i).Within (X.well k i) X.a := by
  have f := G.shape k m h
  have z := Finset.mem_union_left X.C t
  have b := G.token i t w
  obtain ⟨j,v,where'⟩ := G.choose_slot m h t w hit
  obtain ⟨jT,H,Y,_,R,L⟩ := f.slot j v
  have s := b.within
  unfold Section.Within at s
  have := G.margin
  have := b.endWidth
  have eq := G.packed.same_label (G.smalls.sub z) w (G.frames.sub m) h (G.other m z)
    b.used H G.pos G.large (G.frames.tall k m h) Y where' (by omega) (by omega)
    b.length L b.radius R G.trim (G.spacing i t j jT)
  have := G.distinct i t j jT eq
  subst j
  exact ⟨v,(b.within.trans where').weaken (by omega)⟩

end SquareHP.Strip.Diagram.Valid
