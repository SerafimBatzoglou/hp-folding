module

public import SquareFold.ArcSplit

/-! A discrete replacement for interpolation by a decreasing
homeomorphism. Count a wrap in either reading as well as the
change in which lift represents the inner arc. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α : Type} {L : List α} {f : α → ℤ}

def lap (f : α → ℤ) (x y : α) : ℤ := if f x < f y then 0 else 1

def oneTurn (f : α → ℤ) (L : List α) :=
  ∃ M, List.IsRotated L M ∧ M.Pairwise (fun x y => f x < f y)

theorem inside_lap (h : L.Pairwise (fun x y => f x < f y)) : inside (lap f) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    cases L with
    | nil => rfl
    | cons y R => rw [inside,ih b,lap,ite_eq_left (a y (by simp)),add_zero]

theorem oneTurn.budget (h : oneTurn f L) : circuit (lap f) L ≤ 1 := by
  obtain ⟨M,r,s⟩ := h
  rw [circuit_rotate _ r]
  cases M with
  | nil => change (0:ℤ) ≤ 1; omega
  | cons x R =>
    rw [circuit_cons,inside_lap s,zero_add,lap]
    split <;> omega

abbrev Offer := Match ℤ ℤ

namespace Match

def width (m : Offer) : ℤ := if m.singleton then 0 else 2
def front (m : Offer) := m.tip - width m
def left (m : Offer) := if m.centerLeft then m.center else front m
def right (m : Offer) := if m.centerLeft then front m else m.center
def liftBit (m : Offer) : ℤ := if left m + right m < 0 then 0 else 1
def span (n : ℤ) (m : Offer) := n*liftBit m - left m - right m

theorem heads (m : Offer) : left m + right m = m.center + m.tip - width m := by
  unfold left right front
  split <;> omega

end Match

open Match

def advance (n : ℤ) (f : Offer → ℤ) (x y : Offer) := f y - f x + n*lap f x y

def jump (x y : Offer) := lap left x y + lap right x y + (liftBit y - liftBit x)

def nested (n : ℤ) (x y : Offer) :=
  span n x = advance n left x y + advance n right x y + span n y

theorem jump_nonneg (x y : Offer) : 0 ≤ jump x y := by
  unfold jump lap liftBit
  split_ifs <;> omega

theorem arc_account (n : ℤ) (x y : Offer) :
    advance n left x y + advance n right x y + span n y =
      span n x + n*jump x y := by
  unfold advance span jump
  ring

theorem no_jump (n : ℤ) (x y : Offer) (e : jump x y = 0) : nested n x y := by
  rw [nested,arc_account,e,mul_zero,add_zero]

variable {ms : List Offer} {R : Offer → Offer → Prop}

theorem jump_budget (a : oneTurn left ms) (b : oneTurn right ms) : circuit jump ms ≤ 2 := by
  unfold jump
  rw [circuit_add,circuit_add,circuit_delta]
  have h := a.budget
  have g := b.budget
  omega

theorem two_nested (n : ℤ) (a : oneTurn left ms) (b : oneTurn right ms) (h : onCircle R ms) :
    ∃ A B, List.IsRotated ms (A++B) ∧
      A.IsChain (fun x y => R x y ∧ nested n x y) ∧
      B.IsChain (fun x y => R x y ∧ nested n x y) := by
  obtain ⟨A,B,r,s,t⟩ := two_arcs h (fun x y _ => jump_nonneg x y) (jump_budget a b)
  exact ⟨A,B,r,s.imp (fun _ _ e => ⟨e.1,no_jump n _ _ e.2⟩),
    t.imp (fun _ _ e => ⟨e.1,no_jump n _ _ e.2⟩)⟩

end SquareFold.Alignment
