module

public import SquareHP.VisitTouch

/-! The inbound and outbound parts can be joined to the middle
    (marks, second movement, body) on either side independently. -/
@[expose] public section
namespace SquareHP.Draw.Visit

def footprint (g : Visit) (p : Site) := g.interior p ∨ g.body p

structure Parts (g : Visit) (L C R : Regions) : Prop where
  first : Touch L C (southPort g.X g.upper)
  last : Touch C R (westPort g.W g.h)
  apart : Apart L R
  left : ∀ r, r ≤ 4 → ∀ p, L r p → g.interior p ∧ g.a < p.1 ∧
    (p.1 = g.b → p = westPort g.b g.Y r)
  inner : ∀ r, r ≤ 4 → ∀ p, C r p → g.footprint p ∧ g.a < p.1 ∧ p.1 < g.b
  right : ∀ r, r ≤ 4 → ∀ p, R r p → g.interior p ∧ p.1 < g.b ∧
    (p.1 = g.a → p = westPort g.a g.Y r)

variable {g : Visit} {S T K B : Regions} {m n : Costs}

theorem Valid.parts (v : g.Valid) (f : g.firstFan m S) (t : g.secondFan n T)
    (k : g.Marked K) (b : g.Mounted B) :
    g.Parts (g.inbound S) (g.middle K T B) g.outbound := by
  have w := v
  unfold Valid at w
  constructor
  · apply (v.in_mark f k).append
    intro r i s j p a h
    have l := v.in_clear f i a
    rcases h with u|u
    · have := (v.entry_clear t j u).2.2.2.1
      unfold lower at this
      omega
    exact l.2.2.2.1 (b.box s j p u)
  · apply Touch.prepend
    · apply (v.body_out b).prepend
      intro r i s j p a h
      have := (v.entry_clear t i a).2.1
      have := (v.out_clear j h).2.1
      omega
    intro r i s j p a h
    have := (k.box r i p a).1
    have := (v.out_clear j h).2.1
    omega
  · intro r i s j p a h
    have := (v.in_clear f i a).2.1
    have := (v.out_clear j h).2.1
    omega
  · intro r i p a
    have := v.in_clear f i a
    exact ⟨this.1,by omega,this.2.2.2.2.1⟩
  · intro r i p a
    rcases a with u|u|u
    · obtain ⟨a,l,h,_⟩ := v.mark_clear (k.box r i p u)
      exact ⟨.inl a,l,h⟩
    · obtain ⟨a,l,h,_⟩ := v.entry_clear t i u
      exact ⟨.inl a,by omega,h⟩
    have h := b.box r i p u
    refine ⟨.inr h,?_⟩
    unfold body at h
    omega
  intro r i p a
  have := v.out_clear i a
  exact ⟨this.1,by omega,this.2.2.2⟩

end SquareHP.Draw.Visit
