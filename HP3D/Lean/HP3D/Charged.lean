module

public import HP3D.Segment

/-! Stage 14, equation (1), for arbitrary competing folds of every input. -/
@[expose] public section
namespace HP3D
open FccHP Letter

inductive Shape
  | polar (n : ℕ)
  | chain (l : ℕ) (a : Gaps) (r : ℕ)
  deriving DecidableEq

namespace Shape

def word : Shape → Word
  | polar n => List.replicate n P
  | chain l a r => tails l (core a) r

def push : Letter → Shape → Shape
  | P, polar n => polar (n+1)
  | P, chain l a r => chain (l+1) a r
  | H, polar n => chain 0 [] n
  | H, chain l a r => chain 0 (l :: a) r

@[simp] theorem word_push (c : Letter) (d : Shape) :
    word (push c d) = c :: word d := by
  cases c <;> cases d <;>
    simp [push,word,tails,core,List.replicate_succ,List.append_assoc]

def parse : Word → Shape
  | [] => polar 0
  | c :: u => push c (parse u)

@[simp] theorem word_parse (w : Word) : word (parse w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [parse,word_push,ih]

@[simp] theorem parse_polar (n : ℕ) : parse (List.replicate n P) = polar n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, parse, ih]; rfl

theorem parse_left (l : ℕ) (v : Word) (a : Gaps) (r : ℕ)
    (e : parse v = chain 0 a r) :
    parse (List.replicate l P ++ v) = chain l a r := by
  induction l with
  | zero => simpa using e
  | succ l ih => rw [List.replicate_succ, List.cons_append, parse, ih]; rfl

@[simp] theorem parse_word (d : Shape) : parse (word d) = d := by
  cases d with
  | polar n => exact parse_polar n
  | chain l a r =>
    apply parse_left l
    induction a with
    | nil => simp [core,parse,push]
    | cons k a ih =>
      rw [core,List.cons_append, List.append_assoc, parse, parse_left k _ _ _ ih]
      rfl

def size : Shape → ℕ
  | polar _ => 0
  | chain _ a _ => a.length + 1

theorem h_word (d : Shape) : (hs d.word).card = d.size := by
  cases d with
  | polar n =>
    have e : hs (List.replicate n P) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      simp [List.get_eq_getElem]
    rw [word,e]
    rfl
  | chain l a r =>
    rw [word, ← region_strip, Segment.region,
      Finset.card_image_of_injective _ (Segment.injective _), h_core]
    rfl

def gaps : Shape → Gaps
  | polar _ => []
  | chain _ a _ => a

end Shape

theorem charged_tails (l : ℕ) (a : Gaps) (r : ℕ) (f : Fold (tails l (core a) r)) :
    ((strip l (core a) r).cut f).deficit + 4 * f.score +
    2 * positives a + 3 * (groups a + longs a) = 20 * (a.length + 1) + 4 := by
  have eq := charged_identity ((strip l (core a) r).cut f)
  rw [strip_score] at eq
  exact eq

theorem charged (w : Word) (f : Fold w) :
    4 * f.score + 2 * positives (Shape.parse w).gaps +
    3 * (groups (Shape.parse w).gaps + longs (Shape.parse w).gaps) ≤
    20 * (hs w).card + 4 := by
  suffices h : ∀ d : Shape, ∀ g : Fold d.word,
      4 * g.score + 2 * positives d.gaps + 3 * (groups d.gaps + longs d.gaps) ≤
      20 * (hs d.word).card + 4 by
    have t := h (Shape.parse w)
    rw [Shape.word_parse] at t
    exact t f
  intro d g
  rw [Shape.h_word]
  cases d with
  | polar n =>
    have e := g.score_le
    rw [Shape.h_word, Shape.size] at e
    simp [Shape.gaps, Shape.size, positives, groups, starts, longs, Nat.eq_zero_of_le_zero e]
  | chain l a r =>
    change Fold (tails l (core a) r) at g
    have e := charged_tails l a r g
    simp only [Shape.word,Shape.gaps,Shape.size]
    omega

end HP3D
