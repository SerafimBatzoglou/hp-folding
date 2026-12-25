module

public import FccHP.TestLaw

/-! Transport a two-row statement from a subword to a larger
word. Both sets of literal indices stay unchanged. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

def AtCut (pos : 0 < bits) (s : ℕ) (role : Role) (xs : List (Tag (period bits))) :=
  ∀ ⦃w : Word⦄ ⦃o : ℕ⦄, Enclosed w o ((seven bits pos).strand xs) →
    let e := o+((seven bits pos).strand xs).length
    Law pos s role (Row pos w o e s) (Row pos w o e (s+1))

theorem cut_left (p : Decodes pos l m xs) (q : Decodes pos m r ys)
    (lo : l ≤ s) (hi : s+1 < m) (h : AtCut pos s role xs) :
    AtCut pos s role (xs++ys) := by
  intro w o g
  rw [strand_append] at g
  have first := g.left (strand_ends _ _)
  have u := p first
  have t := q (g.right (strand_ends _ _))
  simp only [strand_append,List.length_append,← Nat.add_assoc]
  rw [u.left t lo (by omega),u.left t (by omega) hi]
  exact h first

theorem cut_right (p : Decodes pos l m xs) (q : Decodes pos m r ys)
    (lo : m ≤ s) (hi : s+1 < r) (h : AtCut pos s role ys) :
    AtCut pos s role (xs++ys) := by
  intro w o g
  rw [strand_append] at g
  have second := g.right (strand_ends _ _)
  have u := p (g.left (strand_ends _ _))
  have t := q second
  simp only [strand_append,List.length_append,← Nat.add_assoc]
  rw [u.right t lo (by omega),u.right t (by omega) hi]
  exact h second

theorem single_neutral (free : role ≠ .borrower) (lo : l ≤ s) (hi : s+1 < r)
    (top : r ≤ 108*bits) : AtCut pos s role (single pos l r) := by
  intro w o h
  obtain ⟨A,p⟩ := read_forward (by omega : l < r) h
  have lt : s < 108*bits := by omega
  apply law_neutral free (p.atRow s lo (by omega))
  intro y mem
  rw [((course_row p top lt).mp mem).2.2]
  exact pass_normal p lo hi

theorem loop_neutral (lo : l ≤ s) (hi : s+1 < r) (top : r ≤ 108*bits) :
    AtCut pos s .outer (excursion pos l r) := by
  intro w o h
  obtain ⟨_,_,A,B,C,p⟩ := read_loop (by omega : l < r) h
  have lt : s < 108*bits := by omega
  have mem := (p.members (x := A s) top lt).mpr ⟨lo,by omega,.inl rfl⟩
  apply law_neutral (by decide) mem
  intro y inRow
  rcases ((p.members top lt).mp inRow).2.2 with rfl|rfl|rfl
  · exact pass_normal p.one lo hi
  · exact pass_normal p.two lo hi
  · exact pass_normal p.three lo hi

end FccHP.Seven
