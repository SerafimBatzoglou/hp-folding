module

public import CubicHP.RowOpt
public import CubicHP.IntervalProof

/-! A deterministic traceback. Positive widths partition the physical
row. The witnesses retain the rule numbers as well as the prices. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier.Interval.Opt

structure Move where
  width : ℕ
  pick : Pick
  deriving Repr

def value : List Move → ℕ
  | [] => 0
  | d::ds => d.pick.fee + value ds

inductive Follows (l h : Bool) : Stream → List Move → Prop
  | nil : Follows l h [] []
  | cons {s t q ds} : s ≠ [] → Legal l h s q → Follows l h t ds →
      Follows l h (s++t) (⟨s.length,q⟩::ds)

def width (l h : Bool) : Stream → ℕ
  | [] => 0
  | x::xs => choice l h x xs + 1

def first (l h : Bool) (s : Stream) : Move :=
  ⟨width l h s, best l h (s.take (width l h s))⟩

def rest (l h : Bool) (s : Stream) := s.drop (width l h s)

def trace (l h : Bool) : ℕ → Stream → List Move
  | 0,_ => []
  | _+1,[] => []
  | n+1,x::xs => first l h (x::xs) :: trace l h n (rest l h (x::xs))

def plan (l h : Bool) (s : Stream) := trace l h s.length s

variable {l h : Bool} {s : Stream} {ds : List Move}

theorem width_le (l h : Bool) (s : Stream) : width l h s ≤ s.length := by
  cases s with
  | nil => exact le_rfl
  | cons x xs => exact Nat.succ_le_succ (chosen_le l h x xs)

theorem traced (l h : Bool) (n : ℕ) (s : Stream) (b : s.length ≤ n) :
    Follows l h s (trace l h n s) ∧ value (trace l h n s) = score l h s := by
  induction n generalizing s with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)
    exact ⟨.nil,rfl⟩
  | succ n ih =>
    cases s with
    | nil => exact ⟨.nil,rfl⟩
    | cons x xs =>
      have w := width_le l h (x::xs)
      have z : 0 < width l h (x::xs) := Nat.succ_pos _
      have small : (rest l h (x::xs)).length ≤ n := by
        rw [rest,List.length_drop]; omega
      obtain ⟨a,e⟩ := ih _ small
      rw [trace]
      constructor
      · have d : (List.take (width l h (x::xs)) (x::xs)).length = width l h (x::xs) := by
          rw [List.length_take, Nat.min_eq_left w]
        have pos := List.ne_nil_of_length_pos (show 0 < ((x::xs).take (width l h (x::xs))).length by rw [d]; exact z)
        have g := Follows.cons pos (best_legal l h _) a
        rw [rest, List.take_append_drop, d] at g
        exact g
      · rw [value,e,step l h x xs]
        rfl

theorem follows (l h : Bool) (s : Stream) : Follows l h s (plan l h s) :=
  (traced l h _ s le_rfl).1

theorem attains (l h : Bool) (s : Stream) : value (plan l h s) = score l h s :=
  (traced l h _ s le_rfl).2

theorem Follows.can (a : Follows l h s ds) : Can l h s (value ds) := by
  induction a with
  | nil => exact .idle _
  | cons _ e _ ih => exact e.can.add ih

theorem Follows.size (a : Follows l h s ds) : ds.length ≤ s.length ∧ value ds ≤ 111*s.length := by
  induction a with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | @cons u v q ds g e _ ih =>
    have := List.length_pos_of_ne_nil g
    have := e.bound
    rw [List.length_append,List.length_cons,value]
    change _ ∧ q.fee + value ds ≤ _
    omega

theorem bounded (l h : Bool) (s : Stream) : score l h s ≤ 111*s.length :=
  attains l h s ▸ (follows l h s).size.2

theorem exact_price (l h : Bool) (s : Stream) (n : ℕ) :
    Can l h s n ↔ n ≤ value (plan l h s) := by
  constructor
  · intro a; rw [attains]; exact optimal a
  · exact (follows l h s).can.lower

open Bands

theorem supplies_iff (w : Word) (r : Rows) : Supplies w r ↔
    ∀ l h i j, value (plan l h (row w i j)) ≤ (r i (l,h,j)).price := by
  constructor
  · intro a l h i j; exact a l h i j _ (follows _ _ _).can
  · intro a l h i j n e; exact ((exact_price _ _ _ _).mp e).trans (a l h i j)

/-- It suffices to realize the selected plans and pay the cuts
on those same tilings. -/
def Construction : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w → ∃ a : Tilings,
    (∀ l h i j, value (plan l h (row w i j)) ≤ (rows a i (l,h,j)).price) ∧
    ∀ t u, ∃ s : Slide.Roll, s.Correct (minority w) (rows a false t) (rows a true u) ∧
      ∀ j < s.size, s.Paid j (c w).score

theorem Construction.build (a : Construction) : Interval.Construction := by
  obtain ⟨c,p,g⟩ := a
  refine ⟨c,p,fun w e => ?_⟩
  obtain ⟨t,b,r⟩ := g w e
  exact ⟨t,(supplies_iff _ _).mpr b,r⟩

end Frontier.Interval.Opt

theorem plans_suffice (h : Frontier.Interval.Opt.Construction) : Target := intervals_suffice h.build

end CubicHP.Ratio
