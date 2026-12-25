module
public import TriAPX.OrdinaryRoof

/-! A joint spelling with room for the third sector. The third text
is translated as a whole, retaining its tags and all its separations. -/
@[expose] public section
namespace TriAPX

def Triples.delay {α : Type} (D : Triples α) (n : ℕ) : Triples α where
  s := n + D.s
  pos a := n + D.pos a
  tag := D.tag
  positive := D.positive
  stop a := by have := D.stop a; omega
  apart a b g := by have := D.apart a b g; omega

namespace Slots

theorem Outer.frame_buffered {k : ℕ} {T : ℤ} (A : Outer k T) :
    A.frameText.Buffered := by
  intro a
  unfold Outer.frameText
  have h := A.tick_bounds (l := A.S.K) (r := A.S.K+25*spanBudget k T)
    A.S.down.le (by have := A.S.down; have := A.budget_pos; omega) a
  change 2 ≤ (A.tick _ a).toNat+1 ∧
    (A.tick _ a).toNat+1+4*A.rack.markSize a.1+8 ≤ A.framePath.len.toNat
  change _ ∧ _ < A.framePath.len at h
  unfold Strip.steps at h
  omega

namespace GuardScale
variable {k : ℕ} {α : Type} (S : GuardScale k)

def core (_S : GuardScale k) := hub k 35600 (by decide)
def d := S.core.K-S.core.e
def initial := (S.d-1).toNat
def step := (2*S.d).toNat
def start (back : Bool) := if back then S.initial+(S.unit false).frameText.s+S.step else S.initial
def span := S.start true + (S.unit true).frameText.s + S.step

theorem lengths : (S.initial : ℤ) = S.d-1 ∧ (S.step : ℤ) = 2*S.d ∧
    0 < S.step ∧ S.d < S.K := by
  have h : 1 < S.d := S.core.gap
  have g : S.d < S.K := sub_lt_self _ S.core.pos
  unfold initial step
  omega

theorem after (back : Bool) : S.start back + (S.unit back).frameText.s < S.span := by
  have := S.lengths.2.2.1
  cases back <;> simp only [span,start,ite_true,Bool.false_eq_true,ite_false] <;> omega

def assemble (D : Triples (α × Bool)) : Triples.Inlay α Bool (Fin (4*k)) where
  outer := D.delay S.span
  part b := (S.unit b).frameText
  start := S.start
  rev _ := false
  buffer b := (S.unit b).frame_buffered
  fits b := (S.after b).le.trans (Nat.le_add_right _ _)
  clear a b := .inr ((S.after b).trans_le (Nat.le_add_right _ _))
  order b c ne := by
    cases b <;> cases c <;> first | exact (ne rfl).elim |
      (simp only [start,ite_true,Bool.false_eq_true,ite_false]; omega)

abbrev joint (D : Triples (α × Bool)) := (S.assemble D).host

theorem paired (D : Triples (α × Bool)) (h : D.Paired) : (S.joint D).Paired :=
  (S.assemble D).paired h (fun b => (S.unit b).paired_frame)

def third (D : Triples (α × Bool)) : D.Insert (S.joint D) where
  start := S.span
  rev := false
  key a := (.inl a.1,a.2)
  room := le_rfl
  tag _ := rfl
  place a := by
    change ((S.span + D.pos a : ℕ) : ℤ) = _
    simp

end GuardScale
end Slots
end TriAPX
