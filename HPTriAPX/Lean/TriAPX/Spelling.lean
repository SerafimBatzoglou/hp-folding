module
public import TriAPX.RowOrder

/-! Spell an actual HP word from a finite family of positioned blocks.
A label j contributes 2j+1 hydrophobic letters. The inclusive core
interval is 0 through s, with a quadratic all-P tail on each side. -/
@[expose] public section
namespace TriAPX
open Finset

structure Spelling (α : Type) where
  s : ℕ
  pos : α → ℕ
  label : α → ℕ
  stop : ∀ a, pos a + 4*label a ≤ s
  apart : ∀ a b, a ≠ b →
    pos a + 4*label a + 3 ≤ pos b ∨ pos b + 4*label b + 3 ≤ pos a

namespace Spelling
variable {α : Type} (B : Spelling α)

def pad := (2*B.s+1)^2+1
def width := B.pad+B.s+1+B.pad
def base (a : α) := B.pad+B.pos a

theorem place (a : α) (k : ℕ) (h : k ≤ 2*B.label a) :
    B.pad ≤ B.base a+2*k ∧ B.base a+2*k ≤ B.pad+B.s := by
  unfold base
  have := B.stop a
  omega

theorem separate (a b : α) (ne : a ≠ b) {k j : ℕ}
    (h : k ≤ 2*B.label a) (t : j ≤ 2*B.label b) :
    B.base a+2*k+3 ≤ B.base b+2*j ∨ B.base b+2*j+3 ≤ B.base a+2*k := by
  unfold base
  have := B.apart a b ne
  omega

variable [Fintype α]

def letter (i : ℕ) : Letter :=
  if ∃ a, B.base a ≤ i ∧ i ≤ B.base a+4*B.label a ∧ (i-B.base a)%2 = 0 then .H else .P

def word : Word := (List.range B.width).map B.letter

theorem length : B.word.length = B.width := by simp [word]

theorem letter_at (i : Idx B.word) : B.word.get i = B.letter i.val := by
  change B.word[i.val] = _
  simp only [word,List.getElem_map,List.getElem_range]

theorem hit (i : Idx B.word) :
    i ∈ hs B.word ↔ ∃ a, ∃ k ≤ 2*B.label a, i.val = B.base a+2*k := by
  rw [mem_hs,B.letter_at,letter]
  split
  · rename_i h
    obtain ⟨a,u,v,t⟩ := h
    exact iff_of_true rfl ⟨a,(i.val-B.base a)/2,by omega,by omega⟩
  rename_i h
  refine iff_of_false (by decide) ?_
  rintro ⟨a,k,le,eq⟩
  exact h ⟨a,by omega,by omega,by omega⟩

theorem core {i : Idx B.word} (h : i ∈ hs B.word) :
    B.pad ≤ i.val ∧ i.val ≤ B.pad+B.s := by
  obtain ⟨a,k,t,e⟩ := (B.hit i).mp h
  rw [e]
  exact B.place a k t

theorem tailed : Tailed B.word B.s := by
  constructor
  · intro i u j v
    have := B.core u
    have := B.core v
    omega
  · intro i u
    have := B.core u
    unfold pad at this
    omega
  intro i u
  have := B.core u
  have len := B.length
  unfold width at len
  unfold pad at this len
  omega

theorem isolated : Isolated B.word := by
  constructor
  · intro i u
    have := B.tailed.left i u
    have := B.tailed.right i u
    omega
  intro i u j v
  obtain ⟨a,k,t,e⟩ := (B.hit i).mp u
  obtain ⟨b,l,s,f⟩ := (B.hit j).mp v
  by_cases eq : a = b
  · subst b
    omega
  have := B.separate a b eq t s
  omega

end Spelling
end TriAPX
