module

public import SquareHP.VisitClear

/-! Contact with the marks and the body. These hypotheses describe
    only the drawn pieces, independently of their incoming movements. -/
@[expose] public section
namespace SquareHP.Draw.Visit
variable (g : Visit)

structure Marked (K : Regions) : Prop where
  box : ∀ r : ℕ, r ≤ 4 → ∀ p, K r p → g.markBox p
  ends : ∀ r : ℕ, r ≤ 4 → K r (southPort g.X g.upper r) ∧ K r (southPort g.X g.lower r)
  exclusive : ∀ r : ℕ, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, K r p → K s p → r = s

structure Mounted (B : Regions) : Prop where
  box : ∀ s, s ≤ 4 → ∀ p, B s p → g.body p
  start : ∀ r : ℕ, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, B s p → g.E ≤ p.1 →
    p.2 = g.h-((r:ℤ)-2) → r = s ∧ p = westPort g.E g.h r
  finish : ∀ r : ℕ, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, B s p → p.1 ≤ g.W →
    p.2 = g.h-((r:ℤ)-2) → r = s ∧ p = westPort g.W g.h r

def middle (K T B : Regions) := mergeSites K (mergeSites (g.approach T) B)

variable {g} {S T K B : Regions} {m n : Costs}

theorem Valid.in_mark (v : g.Valid) (f : g.firstFan m S) (k : g.Marked K) :
    Touch (g.inbound S) K (southPort g.X g.upper) := by
  intro r i s j p a b
  have d := v.in_clear f i a
  have e := k.box s j p b
  have w := d.2.2.2.2.2 (le_antisymm e.2.2.2 d.2.2.1)
  exact ⟨k.exclusive r i s j p (w.symm ▸ (k.ends r i).1) b,w⟩

theorem Valid.mark_entry (v : g.Valid) (k : g.Marked K) (f : g.secondFan n T) :
    Touch K (g.approach T) (southPort g.X g.lower) := by
  apply Touch.symm
  intro r i s j p a b
  have d := v.entry_clear f i a
  have e := k.box s j p b
  have w := d.2.2.2.2.2 (le_antisymm d.2.2.2.1 e.2.2.1)
  exact ⟨k.exclusive r i s j p (w.symm ▸ (k.ends r i).2) b,w⟩

theorem Valid.entry_body (v : g.Valid) (f : g.secondFan n T) (b : g.Mounted B) :
    Touch (g.approach T) B (westPort g.E g.h) := by
  intro r i s j p t u
  have w := v.entry_clear f i t
  exact b.start r i s j p u w.2.1 (w.2.2.2.2.1 (b.box s j p u))

theorem Valid.body_out (v : g.Valid) (b : g.Mounted B) :
    Touch B g.outbound (westPort g.W g.h) := by
  apply Touch.symm
  intro r i s j p a u
  have w := v.out_clear i a
  exact b.finish r i s j p u w.2.1 (w.2.2.1 (b.box s j p u))

theorem Valid.mark_tail (v : g.Valid) (k : g.Marked K) (f : g.secondFan n T) (b : g.Mounted B) :
    Touch K (mergeSites (g.approach T) B) (southPort g.X g.lower) := by
  apply (v.mark_entry k f).append
  exact fun r i s j p q w => (v.mark_clear (k.box r i p q)).2.2.2 (b.box s j p w)

end SquareHP.Draw.Visit
