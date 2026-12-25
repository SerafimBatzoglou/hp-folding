module

public import FccHP.AcrossTag

/-! Read a PP join directly from the binary word, using two HHH
indices and the signed arm at each index. -/
@[expose] public section
namespace FccHP
variable {w : Word} {q k M : ℕ} {L : Alphabet q k M} {i j r : Idx w}
  {b c : Piece w k M} {a t u : Tag q}

namespace Alphabet

theorem Leg.unique (h : L.Leg i b a) (g : L.Leg i c a) : b = c := by
  rcases h.either g.attached with e|e
  · exact e.symm
  · exact (L.unequal a (g.width.symm.trans e.width)).elim

theorem Leg.tag_unique (h : L.Leg i b a) (g : L.Leg i b t) : a = t := by
  obtain ⟨c,other,ne⟩ := h.opposite
  have also := g.either other.attached
  have e := also.resolve_left (fun eq => ne (congrArg Piece.finish eq))
  exact Tag.labels_unique L.guard.size (L.distinct (h.width.symm.trans g.width))
    (L.distinct (other.width.symm.trans e.width))

def Connects (L : Alphabet q k M) (i : Idx w) (a : Tag q) (j : Idx w) (t : Tag q) :=
  ∃ b c : Piece w k M, L.Leg i b a ∧ L.Leg j c t ∧ Along b.start c.start

theorem Connects.symm (h : L.Connects i a j t) : L.Connects j t i a := by
  obtain ⟨b,c,h,g,e⟩ := h
  exact ⟨c,b,g,h,along_symm e⟩

theorem Leg.connects (h : L.Leg i b a) (g : L.Leg j c t) :
    L.Connects i a j t ↔ Along b.start c.start := by
  constructor
  · rintro ⟨b',c',l,r,e⟩
    rwa [h.unique l,g.unique r]
  · exact fun e => ⟨b,c,h,g,e⟩

theorem Connects.unique (h : L.Connects i a j t) (g : L.Connects i a r u)
    (cj : Center j) (cr : Center r) : j = r ∧ t = u := by
  obtain ⟨b,c,hi,hj,e⟩ := h
  obtain ⟨b',c',hi',hr,e'⟩ := g
  rw [← hi.unique hi'] at e'
  have f := line w
  have other : c.start = c'.start := f.unique
    (Fold.PPBond.unique (Fold.PPBond.of_edge e) (Fold.PPBond.of_edge e'))
  have same := c.unique c.start_mem (by rw [other]; exact c'.start_mem)
  subst c'
  have eq := bonded_unique cj cr hj.attached hr.attached c.stop
  subst r
  exact ⟨rfl,hj.tag_unique hr⟩

theorem Programmed.join (h : L.Programmed i) (g : L.Connects i a j t) (mid : Center j) :
    Tag.Join L.optional a t := by
  obtain ⟨b,c,left,right,e⟩ := g
  obtain ⟨r,d,u,cr,leg,edge,pair⟩ := h.partner b a left
  have g' : L.Connects i a r u := ⟨b,d,left,leg,edge⟩
  have eq := g'.unique ⟨b,c,left,right,e⟩ cr mid
  rwa [← eq.2]

end Alphabet

namespace Fold
variable {f : Fold w}

theorem pp_iff (f : Fold w) (h : L.Leg i b a) (g : L.Leg j c t) :
    f.PPBond (f.pos b.start) (f.pos c.start) ↔ L.Connects i a j t := by
  rw [h.connects g]
  constructor
  · rintro ⟨_,_,e,e',_,_,_,_,edge⟩
    rwa [f.unique e,f.unique e'] at edge
  · exact PPBond.of_edge

end Fold
end FccHP
