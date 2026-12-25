module

public import FccHP.Guard

/-! Clock synchronization on two successive markers. In this lemma the
upper pair is read in the same physical direction as the lower pair.
No information about the layer above the upper one is necessary. -/
@[expose] public section
namespace FccHP.Tag
variable {q : ℕ} {P : Tag q → Prop} {x y a b : Tag q}

/-- At the two ends of a program join read the actual signed arms. -/
def Join (P : Tag q → Prop) (x y : Tag q) :=
  y = x.target ∨ (P x ∧ y = x)

theorem Join.symm (h : Join P x y) : Join P y x := by
  rcases h with rfl|⟨e,rfl⟩
  · exact .inl (target_target _).symm
  · exact .inr ⟨e,rfl⟩

/-- A necessary relation at corresponding rows. If either arm is
compulsory, its opposite is determined by the normal program rule. -/
def Correspond (P : Tag q → Prop) (x a : Tag q) :=
  a = x.next.next ∨ P x ∧ P a.flip

theorem Join.correspond (h : Join P x a.flip) : Correspond P x a := by
  rcases h with eq|⟨e,eq⟩
  · left
    simpa only [target,flip_flip] using congrArg flip eq
  · exact .inr ⟨e,eq.symm ▸ e⟩

theorem Correspond.top (h : Correspond P x a) (compulsory : ¬P x) : a = x.next.next :=
  h.resolve_right (fun e => compulsory e.1)

theorem Correspond.bottom (h : Correspond P x a) (compulsory : ¬P a.flip) : a = x.next.next :=
  h.resolve_right (fun e => compulsory e.2)

theorem Guard.no_flip (g : Guard P) (low : x.Follows y) (high : a.Follows b)
    (left : Correspond P x a) (right : Correspond P y b) : y = x.next := by
  rcases follows_iff.mp low with e|rfl
  · exact e
  exfalso
  apply no_opposite g.size x
  by_cases opt : P x
  · have hb := right.top (g.one opt)
    subst b
    have h : P x.flip.flip := by rw [flip_flip]; exact opt
    have free := g.guarded h (Or.inr high)
    rw [left.bottom free.2] at high
    exact high
  · have ha := left.top opt
    subst a
    by_cases e : P x.flip
    · have free := g.guarded e (Or.inl high)
      rw [right.bottom free.2] at high
      exact high
    · rw [right.top e] at high
      exact high

/-- Version that asks for a comparison only at a compulsory crossing. -/
theorem Guard.orientation (g : Guard P) (low : x.Follows y)
    (compare : (¬P x ∨ ¬P y) →
      ∃ a b, a.Follows b ∧ Correspond P x a ∧ Correspond P y b) : y = x.next := by
  have needed : ¬P x ∨ ¬P y := by
    by_cases opt : P x
    · right
      rcases follows_iff.mp low with rfl|rfl
      · exact (g.odd (by rw [parity g.even,g.allow opt])).1
      · exact g.one opt
    · exact .inl opt
  obtain ⟨a,b,h,left,right⟩ := compare needed
  exact g.no_flip low h left right

theorem next_injective : Function.Injective (@next q) := by
  intro a b h
  simpa only [back,flip_flip] using congrArg (fun t : Tag q => t.flip.next.flip) h

/-- Once both layers are oriented, the phase propagates even at
an entirely turning row. -/
theorem Guard.phase (g : Guard P) (left : Correspond P x a)
    (right : Correspond P x.next a.next) : a = x.next.next := by
  by_cases opt : P x
  · have free : Free P x.next := g.odd (by rw [parity g.even,g.allow opt])
    exact next_injective (right.top free.1)
  · exact left.top opt

theorem Guard.crossing (g : Guard P) (join : Join P x a.flip)
    (right : Correspond P x.next a.next) :
    a.flip = x.target ∧ a.flip ≠ x ∧ a.plus = x.plus := by
  rw [g.phase join.correspond right]
  exact ⟨rfl,fun h => target_ne g.size x (congrArg label h.symm),rfl⟩

end FccHP.Tag
