module

public import SquareHP.ResolveSlot

/-! Apply the two triple obstructions using the measured sections.
    They hold against every intersected frame before selecting homes. -/
@[expose] public section
namespace SquareHP.Strip.Diagram.Valid
variable {ι : Type} [LinearOrder ι] {X : Diagram ι}
  (G : X.Valid) {k i j : ι} (m : k ∈ X.F) (h : k ∉ X.D)
  (u : i ∈ X.C) (w : i ∉ X.D) (hit : (X.span i).Hit (X.span k) X.a)
  (v : j ∈ X.C) (t : j ∈ X.T) (z : j ∉ X.D) (meet : (X.span j).Hit (X.span k) X.a)

include G m h u w hit z meet

include v in
theorem single : i = j := by
  by_contra ne
  have f := G.shape k m h
  have b := f.middle false
  have M := G.margin
  have a := Finset.mem_union_right X.T u
  have c := Finset.mem_union_right X.T v
  have := b.length
  obtain ⟨r,s,l⟩ := Section.cover_pair M.2.2.le M.1.le G.tiny f.short
    (G.interior m h a w hit) (G.interior m h c z meet)
    (G.cover i u w) (G.cover j v z) f.within (by omega)
  have := G.smalls.size i a w
  have := G.smalls.size j c z
  have := b.size
  exact G.packed.triple_exclusion (G.smalls.sub a) w (G.smalls.sub c) z ne
    (G.smalls.cover i a w) (G.smalls.cover j c z) G.pos G.large
    (G.frames.sub m) h (G.other m a) (G.other m c) b.used G.small (by omega) r s l

include t in
theorem conflict : False := by
  have f := G.shape k m h
  have b := G.token j t z
  have a := Finset.mem_union_right X.T u
  have c := Finset.mem_union_left X.C t
  have M := G.margin
  obtain ⟨x,y⟩ := G.resolve m h t z meet
  obtain ⟨_,H,_,loc,R,_⟩ := f.slot j x
  obtain ⟨r,s,l⟩ := Section.cover_token M.2.2.le M.1.le G.tiny f.short
    (G.interior m h a w hit) (G.cover i u w) loc y b.endWidth
  have := G.smalls.size i a w
  have := G.nonneg j t
  have := b.endSize
  have ne : j ≠ i := fun e => Finset.disjoint_left.mp G.types t (e.symm ▸ u)
  exact G.packed.triple_exclusion (G.smalls.sub c) z (G.smalls.sub a) w ne
    b.used (G.smalls.cover i a w) G.pos G.large
    (G.frames.sub m) h (G.other m c) (G.other m a) H G.small (by omega) r s l

include G in
omit m h u w hit z meet in
theorem rules : Frames.Rules X.F X.T X.C X.D X.span X.a X.triple :=
  ⟨G.three,fun _ a b _ c d e => (G.resolve a b c d e).1,
    fun _ a b _ c d e _ f g i => G.single a b c d e f g i,
    fun _ a b _ c d e _ f g i => G.conflict a b c d e f g i⟩

end SquareHP.Strip.Diagram.Valid
