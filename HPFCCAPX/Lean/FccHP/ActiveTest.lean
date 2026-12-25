module

public import FccHP.AtCut

/-! Actual closing and opening witnesses are read from the
exposed ports at the first unit boundary. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}
variable {role : Role} {low high : Idx w → Prop}

theorem active_donor (lo : l < s+1) (rest : Decodes pos (s+1) r ys) :
    AtCut pos s .donor (excursion pos l (s+1) ++ ys) := by
  intro w o h
  rw [strand_append] at h
  obtain ⟨_,_,A,B,C,p⟩ := read_loop lo (h.left (strand_ends _ _))
  have next := rest (h.right (strand_ends _ _))
  have lt := next.nonempty
  have top := next.top
  have le : s+1 ≤ 108*bits := by omega
  have first := p.scan le
  simp only [strand_append,List.length_append,← Nat.add_assoc]
  rw [first.left next (by omega : l ≤ s) (by omega),first.right next le_rfl lt]
  obtain ⟨v,mem,port⟩ := next.start
  have adjacent := p.three.last.join port (.inl (by have := p.three.width; omega))
  have closing : (seven bits pos).Closing (calendar bits pos) s (A s) (B s) (C s) v :=
    ⟨mem.2.2.1,adjacent,l,A,B,C,p.excursion,rfl,rfl,rfl⟩
  refine law_donor ?_ (p.one.pass.mid s (by omega) le_rfl)
    (p.two.pass.mid s (by omega) le_rfl) closing
  intro x
  exact (p.members le (by omega : s < 108*bits)).trans (by simp [show l ≤ s by omega])

theorem active_borrower (lo : l < s+1) (hi : s+1 < r) (top : r ≤ 108*bits) :
    AtCut pos s .borrower (single pos l (s+1) ++ excursion pos (s+1) r) := by
  intro w o h
  rw [strand_append] at h
  obtain ⟨U,p⟩ := read_forward lo (h.left (strand_ends _ _))
  obtain ⟨_,_,A,B,C,q⟩ := read_loop hi (h.right (strand_ends _ _))
  have le : s+1 ≤ 108*bits := by omega
  have first := scan_single p le
  have next := q.scan top
  simp only [strand_append,List.length_append,← Nat.add_assoc]
  rw [first.left next (by omega : l ≤ s) (by omega),first.right next le_rfl hi]
  have adjacent := p.last.join q.one.first (.inl (by have := p.width; omega))
  have opening : (seven bits pos).Opening (calendar bits pos) (108*bits) s
      (U s) (A (s+1)) (B (s+1)) (C (s+1)) :=
    ⟨p.pass.mid _ (by omega) le_rfl,adjacent,r-1,A,B,C,by omega,q.excursion,rfl,rfl,rfl⟩
  have step : Normal pos s (U s) := ⟨_,q.one.pass.mid _ le_rfl (by omega),adjacent⟩
  refine ⟨⟨A (s+1),B (s+1),C (s+1),U s⟩,?_,?_,?_,by intro e; contradiction⟩
  · intro _
    exact ⟨p.atRow s (by omega) (by omega),
      (q.members top (by omega)).mpr ⟨le_rfl,hi,.inl rfl⟩,
      (q.members top (by omega)).mpr ⟨le_rfl,hi,.inr (.inl rfl)⟩,opening⟩
  · intro x y mem rev
    rw [((course_row p le (by omega)).mp mem).2.2] at rev
    exact (step.no_reverse rev).elim
  · intro _
    refine ⟨fun x => (course_row p le (by omega)).trans (by simp [show l ≤ s by omega]),
      fun x => (q.members top (by omega)).trans (by simp [hi]),?_,?_⟩
    · exact (q.one.atRow (s+1) le_rfl hi).2.1.trans_le (q.two.atRow (s+1) le_rfl hi).1
    · exact (q.two.atRow (s+1) le_rfl hi).2.1.trans_le (q.three.atRow (s+1) le_rfl hi).1

end FccHP.Seven
