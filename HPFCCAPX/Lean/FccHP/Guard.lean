module

public import FccHP.Tag

/-! The program guard and two consequences for successive HHH types.
The neighbor of a free even type is free regardless of its orientation. -/
@[expose] public section
namespace FccHP.Tag
variable {q : ℕ} {a b : Tag q} {P : Tag q → Prop}

def Free (P : Tag q → Prop) (a : Tag q) := ¬P a ∧ ¬P a.flip

structure Guard (P : Tag q → Prop) : Prop where
  size : 16 ≤ q
  even : q % 2 = 0
  allow : ∀ {a}, P a → a.idx.val % 2 = 0
  one : ∀ {a}, P a → ¬P a.flip
  spaced : ∀ {a : Tag q}, P a.flip → Free P a.next.next

theorem parity (even : q % 2 = 0) (a : Tag q) :
    a.next.idx.val % 2 = 1 - a.idx.val % 2 := by
  have := up_value a.idx
  have := down_value a.idx
  unfold next
  split <;> dsimp only <;> omega

theorem Free.flip (h : Free P a) : Free P a.flip :=
  ⟨h.2,by rw [flip_flip]; exact h.1⟩

theorem Follows.rev (h : a.Follows b) : b.flip.Follows a.flip := by
  unfold Follows
  rw [flip_flip]
  exact h.symm

theorem Follows.oriented (h : a.Follows b) (sign : b.plus = a.plus) : b = a.next := by
  rcases follows_iff.mp h with e|e
  · exact e
  · rw [e] at sign
    simp [flip] at sign

theorem Guard.odd (g : Guard P) (h : a.idx.val % 2 = 1) : Free P a := by
  constructor
  · intro e; have := g.allow e; omega
  · intro e; have h' : a.idx.val % 2 = 0 := g.allow (a := a.flip) e; omega

theorem Guard.neighbor (g : Guard P) (h : Free P a) (e : a.idx.val % 2 = 0)
    (near : a.Follows b ∨ b.Follows a) : Free P b := by
  have nextFree {x : Tag q} (ev : x.idx.val % 2 = 0) : Free P x.next :=
    g.odd (by rw [parity g.even,ev])
  rcases near with left|right
  · rcases follows_iff.mp left with rfl|rfl
    · exact nextFree e
    · exact h.flip
  · rcases follows_iff.mp right.rev with eq|eq
    · have free : Free P b.flip := eq.symm ▸ nextFree (x := a.flip) e
      simpa only [flip_flip] using free.flip
    · rw [flip_flip] at eq
      rw [← eq] at h
      simpa only [flip_flip] using h.flip

theorem Guard.guarded (g : Guard P) (opt : P a.flip)
    (near : a.next.next.Follows b ∨ b.Follows a.next.next) : Free P b := by
  have e : a.idx.val % 2 = 0 := g.allow (a := a.flip) opt
  exact g.neighbor (g.spaced opt) (by rw [parity g.even,parity g.even,e]) near

/-- Two normal joins cannot send a folded-back pair to consecutive rows. -/
theorem no_opposite (size : 16 ≤ q) (a : Tag q) :
    ¬ a.next.next.Follows a.flip.next.next := by
  intro h
  rcases follows_iff.mp h with eq|eq
  · have := congrArg Tag.plus eq
    simp [next,flip] at this
  · have e := congrArg Tag.idx eq
    rcases a with ⟨i,s⟩
    cases s <;> simp [next,flip] at e
    · exact up_four size i (by rw [e,up_down,up_down])
    · exact up_four size i (by rw [← e,up_down,up_down])

end FccHP.Tag
