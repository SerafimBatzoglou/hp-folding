module

public import FccHP.Render

/-! Assign each actual center in a stretch its chronological row.
The arm labels identify a unique even time within one cycle. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

abbrev Row (pos : 0 < bits) (w : Word) (o e : ℕ) :=
  (seven bits pos).rows (calendar bits pos) w o e

abbrev Course (pos : 0 < bits) (l r o e i j : ℕ) (A : ℕ → Idx w) :=
  (seven bits pos).Trace (calendar bits pos) l r o e i j A

theorem course_row (p : Course pos l r o e i j A) (top : r ≤ 108*bits) (lt : s < 108*bits) :
    Row pos w o e s x ↔ l ≤ s ∧ s < r ∧ x = A s := by
  constructor
  · rintro ⟨lo,hi,mid,leg⟩
    obtain ⟨t,l',r',eq⟩ := p.cover x lo hi mid
    subst x
    have same := leg.clock (p.atRow t l' r').2.2.2 lt (by omega)
    subst t
    exact ⟨l',r',rfl⟩
  · rintro ⟨lo,hi,rfl⟩
    exact p.atRow s lo hi

def Shape (pos : 0 < bits) (w : Word) (o e s : ℕ) :=
  (∃ x, Center x ∧ ∀ y, Row pos w o e s y ↔ y = x) ∨
  (∃ l r A B C, r < 108*bits ∧
    (seven bits pos).Excursion (calendar bits pos) l r A B C ∧ l ≤ s ∧ s ≤ r ∧
    ∀ y : Idx w, Row pos w o e s y ↔ y = A s ∨ y = B s ∨ y = C s)

def Crosses (pos : 0 < bits) (w : Word) (o e s : ℕ) :=
  ∃ x y : Idx w, Row pos w o e s x ∧ Row pos w o e (s+1) y ∧
    (seven bits pos).Connects x (calendar bits pos s) y (calendar bits pos (s+1)).flip

structure Scan (pos : 0 < bits) (w : Word) (l r o e : ℕ) : Prop where
  nonempty : l < r
  top : r ≤ 108*bits
  width : o < e
  scope : ∀ s, s < 108*bits → ∀ x : Idx w, Row pos w o e s x → l ≤ s ∧ s < r
  cover : ∀ x : Idx w, o ≤ x.val → x.val < e → Center x →
    ∃ s, l ≤ s ∧ s < r ∧ Row pos w o e s x
  shape : ∀ s, l ≤ s → s < r → Shape pos w o e s
  steps : ∀ s, l ≤ s → s+1 < r → Crosses pos w o e s
  start : ∃ x : Idx w, Row pos w o e l x ∧
    (seven bits pos).Port x (calendar bits pos l).flip o
  finish : ∃ x : Idx w, Row pos w o e (r-1) x ∧
    (seven bits pos).Port x (calendar bits pos (r-1)) (e-1)

theorem Scan.strand (p : Scan pos w 0 (108*bits) o e) :
    (seven bits pos).Strand (calendar bits pos) (108*bits) (Row pos w o e) :=
  ⟨fun s lt => p.shape s (Nat.zero_le _) lt,fun s lt => p.steps s (Nat.zero_le _) lt⟩

end FccHP.Seven
