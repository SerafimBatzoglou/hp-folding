module

public import FccHP.ScanJoin

/-! Three successive visits to a whole interval make one actual
word excursion, including the closing and opening PP edges. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

theorem scan_single (p : Course pos l r o e o (e-1) A) (top : r ≤ 108*bits) :
    Scan pos w l r o e := by
  have n := p.rows
  refine ⟨n,top,p.width,?_,?_,?_,?_,⟨_,p.atRow l le_rfl n,p.first⟩,
    ⟨_,p.atRow (r-1) (by omega) (by omega),p.last⟩⟩
  · intro s lt x h
    obtain ⟨u,v,_⟩ := (course_row p top lt).mp h
    exact ⟨u,v⟩
  · intro x lo hi mid
    obtain ⟨s,u,v,rfl⟩ := p.cover _ lo hi mid
    exact ⟨s,u,v,p.atRow _ u v⟩
  · intro s lo hi
    exact .inl ⟨A s,(p.atRow _ lo hi).2.2.1,fun _ =>
      (course_row p top (hi.trans_le top)).trans (by simp [lo,hi])⟩
  · intro s lo hi
    exact ⟨_,_,p.atRow _ lo (by omega),p.atRow _ (by omega) hi,p.pass.step _ lo (by omega)⟩

structure Loop (pos : 0 < bits) (l r o a b e : ℕ) (A B C : ℕ → Idx w) : Prop where
  one : Course pos l r o a o (a-1) A
  two : Course pos l r a b (b-1) a B
  three : Course pos l r b e b (e-1) C

namespace Loop
variable (p : Loop pos l r o a b e A B C)
include p

theorem excursion : (seven bits pos).Excursion (calendar bits pos) l (r-1) A B C := by
  have := p.one.rows
  have := p.one.width
  have := p.two.width
  refine ⟨by omega,p.one.pass,p.two.pass,p.three.pass,
    p.one.last.join p.two.last (.inl (by omega)),
    p.two.first.join p.three.first (.inl (by omega)),?_⟩
  intro s lo hi eq
  have m := (p.one.atRow s lo (by omega)).2.1
  rw [eq] at m
  have := (p.three.atRow s lo (by omega)).1
  omega

theorem members (top : r ≤ 108*bits) (lt : s < 108*bits) :
    Row pos w o e s x ↔ l ≤ s ∧ s < r ∧ (x = A s ∨ x = B s ∨ x = C s) := by
  have oa := p.one.width
  have ab := p.two.width
  have be := p.three.width
  have r1 := course_row (x := x) p.one top lt
  have r2 := course_row (x := x) p.two top lt
  have r3 := course_row (x := x) p.three top lt
  unfold Row at *
  rw [rows_join oa.le (ab.trans be).le,rows_join ab.le be.le,r1,r2,r3]
  by_cases lo : l ≤ s <;> by_cases hi : s < r <;> simp [lo,hi]

theorem scan (top : r ≤ 108*bits) : Scan pos w l r o e := by
  have n := p.one.rows
  have oa := p.one.width
  have ab := p.two.width
  have be := p.three.width
  have one (s : ℕ) (lo : l ≤ s) (hi : s < r) : Row pos w o e s (A s) :=
    (p.members top (hi.trans_le top)).mpr ⟨lo,hi,.inl rfl⟩
  refine ⟨n,top,by omega,?_,?_,?_,?_,⟨_,one l le_rfl n,p.one.first⟩,?_⟩
  · intro s lt x h
    obtain ⟨u,v,_⟩ := (p.members top lt).mp h
    exact ⟨u,v⟩
  · intro x lo hi mid
    have use (s : ℕ) (low : l ≤ s) (high : s < r) (mem : x = A s ∨ x = B s ∨ x = C s) :=
      (p.members top (high.trans_le top)).mpr ⟨low,high,mem⟩
    by_cases left : x.val < a
    · obtain ⟨s,u,v,t⟩ := p.one.cover _ lo left mid
      exact ⟨s,u,v,use s u v (.inl t)⟩
    by_cases near : x.val < b
    · obtain ⟨s,u,v,t⟩ := p.two.cover _ (by omega) near mid
      exact ⟨s,u,v,use s u v (.inr (.inl t))⟩
    · obtain ⟨s,u,v,t⟩ := p.three.cover _ (by omega) hi mid
      exact ⟨s,u,v,use s u v (.inr (.inr t))⟩
  · intro s lo hi
    exact .inr ⟨l,r-1,A,B,C,by omega,p.excursion,lo,by omega,fun _ =>
      (p.members top (hi.trans_le top)).trans (by simp [lo,hi])⟩
  · intro s lo hi
    exact ⟨_,_,one _ lo (by omega),one _ (by omega) hi,p.one.pass.step _ lo (by omega)⟩
  · refine ⟨C (r-1),?_,p.three.last⟩
    exact (p.members top (by omega)).mpr ⟨by omega,by omega,.inr (.inr rfl)⟩

end Loop
end FccHP.Seven
