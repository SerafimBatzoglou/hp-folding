module
public import TriAPX.SeriesBudget

/-! Combine positioned families of paired triples into a single core
clock. Each inserted interval can be independently reversed. -/
@[expose] public section
namespace TriAPX.Triples
variable {α β γ : Type}

def facing (D : Triples α) (b : Bool) := if b then D.mirror else D

theorem facing_size (D : Triples α) (b : Bool) : (D.facing b).s = D.s := by
  cases b <;> rfl

theorem facing_tag (D : Triples α) (b : Bool) (a : α) : (D.facing b).tag a = D.tag a := by
  cases b <;> rfl

def Buffered (D : Triples α) := ∀ a, 2 ≤ D.pos a ∧ D.pos a+4*D.tag a+8 ≤ D.s

theorem Buffered.facing {D : Triples α} (h : D.Buffered) (b : Bool) : (D.facing b).Buffered := by
  intro a
  have := h a
  cases b
  · exact h a
  change 2 ≤ D.s-(D.pos a+4*D.tag a+6) ∧ D.s-(D.pos a+4*D.tag a+6)+4*D.tag a+8 ≤ D.s
  omega

structure Inlay (α β γ : Type) where
  outer : Triples (α × Bool)
  part : β → Triples (γ × Bool)
  start : β → ℕ
  rev : β → Bool
  buffer : ∀ b, (part b).Buffered
  fits : ∀ b, start b + (part b).s ≤ outer.s
  clear : ∀ a b, outer.pos a + 4*outer.tag a+6 < start b ∨ start b+(part b).s < outer.pos a
  order : ∀ b c, b ≠ c → start b+(part b).s ≤ start c ∨ start c+(part c).s ≤ start b

namespace Inlay
abbrev Key (α β γ : Type) := α ⊕ (β × γ)
variable (L : Inlay α β γ)

def localText (b : β) := (L.part b).facing (L.rev b)

def pos : Key α β γ × Bool → ℕ
  | (.inl a,t) => L.outer.pos (a,t)
  | (.inr (b,c),t) => L.start b + (L.localText b).pos (c,t)

def tag : Key α β γ × Bool → ℕ
  | (.inl a,t) => L.outer.tag (a,t)
  | (.inr (b,c),t) => (L.part b).tag (c,t)

def inside (b : β) (u : γ × Bool) : Key α β γ × Bool := (.inr (b,u.1),u.2)

theorem interval (b : β) (u : γ × Bool) :
    L.start b+2 ≤ L.pos (inside b u) ∧
    L.pos (inside b u)+4*L.tag (inside b u)+8 ≤ L.start b + (L.part b).s := by
  have h := (L.buffer b).facing (L.rev b) u
  rw [facing_size,facing_tag] at h
  change L.start b+2 ≤ L.start b+((L.part b).facing (L.rev b)).pos u ∧
    L.start b+((L.part b).facing (L.rev b)).pos u+4*(L.part b).tag u+8 ≤ _
  omega

theorem separate (a : α × Bool) (b : β) (u : γ × Bool) :
    L.outer.pos a+4*L.outer.tag a+9 ≤ L.pos (inside b u) ∨
      L.pos (inside b u)+4*L.tag (inside b u)+9 ≤ L.outer.pos a := by
  have := L.clear a b
  have := L.interval b u
  omega

theorem internal (b c : β) (u v : γ × Bool)
    (ne : (inside b u : Key α β γ × Bool) ≠ inside c v) :
    L.pos (inside b u)+4*L.tag (inside b u)+9 ≤ L.pos (inside c v) ∨
    L.pos (inside c v)+4*L.tag (inside c v)+9 ≤ L.pos (inside b u) := by
  by_cases h : b = c
  · subst c
    have g := (L.localText b).apart u v (by rintro rfl; exact ne rfl)
    have e (w : γ × Bool) : L.tag (inside b w) = (L.localText b).tag w :=
      ((L.part b).facing_tag _ w).symm
    rw [e,e]
    change L.start b + (L.localText b).pos u + _ + 9 ≤ L.start b + (L.localText b).pos v ∨
      L.start b + (L.localText b).pos v + _ + 9 ≤ L.start b + (L.localText b).pos u
    omega
  have := L.order b c h
  have := L.interval b u
  have := L.interval c v
  omega

end Inlay
end TriAPX.Triples
