module

public import SquareFold.SiteLabel

/-! Apply the erasure rules to ordinary units and truncate a
terminal overlap to its first sites. After a switch the first
advance is odd and the tail, if any, has length two. -/
@[expose] public section
namespace SquareFold.Sites
open Drawing SquareFold.Units
open Replay (Gaps requestSide label beginSide)

variable {s t : Finset ℤ} {a x u r : ℤ} {P : ℤ → Prop} {p : ℕ}

theorem odd_enter {ds : Gaps} (prev : P u) (lo : 3 ≤ x-u) (odd : (x-u)%2=1)
    (rest : Chain ds r (fun i => P (x+i))) :
    Chain (3::ds) (x+r-u) (fun i => P (u+i)) := by
  rw [show x+r-u=x-u+r by omega]
  have size : Size 3 (x-u) := ⟨lo,odd,by intro; omega⟩
  refine Chain.step (by simpa using prev) (by decide) size (by intro; omega) ?_
  rw [show (fun i => P (u+(x-u+i)))=(fun i => P (x+i)) by
    funext i; rw [show u+(x-u+i)=x+i by omega]]
  exact rest

def full (m : Bool) (p : ℕ) (i j : Tag.T) : Gaps :=
  if p=0 then requestSide m i j else 3::(beginSide i).tail

def trunc (p : ℕ) (i : Tag.T) : Gaps :=
  if p=0 then [(label i).headD 0] else [3]

theorem Head.full_chain (h : Head s t a x P) (prev : P u) (en : Entry s a x u p)
    (m : Bool) (j : Tag.T) :
    Chain (full m p (Tag.code s t a) j) (x+extra s a-u) (fun i => P (u+i)) := by
  unfold full
  split
  · subst p
    apply (h.advance prev en).weaken
    have q := Replay.ordinary_checked m (Tag.code s t a) j
    simp only [Replay.ordinaryTest,Bool.and_eq_true] at q
    exact q.1.1.2
  obtain ⟨lo,odd⟩ := en.turn ‹_›
  exact odd_enter prev lo odd h.plain_tail

theorem Head.last_chain (h : Head s t a x P) (prev : P u) (en : Entry s a x u p) :
    Chain (trunc p (Tag.code s t a)) (x-u) (fun i => P (u+i)) := by
  unfold trunc
  split
  · subst p
    exact h.stop prev en
  obtain ⟨lo,odd⟩ := en.turn ‹_›
  have z := odd_enter prev lo odd (r := 0) (ds := []) (.nil (by simpa using h.start))
  rwa [add_zero] at z

open Replay (translate)

theorem full_rule (m : Bool) (lo : p ≤ 2) (i j : Tag.T) :
    let b := translate m p (.pair i j)
    b.mode = 0 ∧ History.side p b b.a = full m p i j ∧
      History.side p b b.b = full m p j i := by
  have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases this with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem last_rule (lo : p ≤ 2) (i j : Tag.T) :
    let b := translate true p (.last i j)
    History.side p b b.a = trunc p i ∧ History.side p b b.b = trunc p j := by
  have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases this with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

end SquareFold.Sites
