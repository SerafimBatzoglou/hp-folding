module

public import FccHP.VisitLegs

/-! Read word bonds in both directions. A nonempty inserted P
spacer prevents every connection between the separated visits. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

namespace VisitAt
variable (h : VisitAt w L o a)
include h

theorem classify {b : Piece w k M} (leg : L.Leg h.mid b t) :
    (t = a.flip ∧ b.start.val = o) ∨
    (t = a ∧ b.start.val+1 = o+(L.visit a).length) := by
  obtain ⟨x,y,hx,hy,l,r⟩ := h.legs
  rcases hy.either leg.attached with rfl|g
  · exact .inr ⟨leg.tag_unique hy,r⟩
  · rw [g.unique hx] at leg ⊢
    exact .inl ⟨leg.tag_unique hx,l⟩

theorem edge_iff {b c : Tag q} (g : VisitAt w L n t) (le : o+(L.visit a).length ≤ n) :
    L.Connects h.mid b g.mid c ↔
      o+(L.visit a).length = n ∧ b = a ∧ c = t.flip := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,y,hx,hy,edge⟩
    have la : 2 ≤ (L.visit a).length := by
      rw [Alphabet.visit_length]; have := L.half_pos a; omega
    have lt : 2 ≤ (L.visit t).length := by
      rw [Alphabet.visit_length]; have := L.half_pos t; omega
    unfold Along at edge
    rcases h.classify hx with u|u <;> rcases g.classify hy with v|v
    · omega
    · omega
    · exact ⟨by omega,u.1,v.1⟩
    · omega
  · rintro ⟨e,rfl,rfl⟩
    exact h.connects g e

theorem programmed {p : ℕ} {b : Tag q} (g : VisitAt w L n t) (u : VisitAt w L p b)
    (prev : n+(L.visit t).length = o) (next : o+(L.visit a).length = p)
    (inJoin : Tag.Join L.optional t a.flip) (outJoin : Tag.Join L.optional a b.flip) :
    L.Programmed h.mid := by
  obtain ⟨x,y,hx,hy,_,_⟩ := h.legs
  refine ⟨⟨_,_,hx⟩,?_⟩
  intro z d leg
  rcases h.classify leg with ⟨rfl,_⟩|⟨rfl,_⟩
  · obtain ⟨_,c,_,t',_,_⟩ := g.legs
    exact ⟨_,_,_,g.center,t',(leg.connects t').mp (g.connects h prev).symm,inJoin.symm⟩
  · obtain ⟨c,_,b',_,_,_⟩ := u.legs
    exact ⟨_,_,_,u.center,b',(leg.connects b').mp (h.connects u next),outJoin⟩

end VisitAt
end FccHP
