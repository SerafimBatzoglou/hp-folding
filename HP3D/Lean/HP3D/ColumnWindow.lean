module

public import HP3D.ColumnMask

/-! Bracket an arbitrary interval of emitted columns by cuts in the HP string. Both masks can use the same cuts. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

structure Near (a : Gaps) (x i : ℕ) : Prop where
  size : i ≤ a.length
  le : x ≤ span (a.take i)
  hi : span (a.take i) ≤ x+1
  first : ∀ j, x ≤ span (a.take j) → i ≤ j

theorem near (a : Gaps) {x : ℕ} (h : x ≤ span a) : ∃ i, Near a x i := by
  have e : ∃ i, x ≤ span (a.take i) := ⟨a.length,by simpa using h⟩
  let i := Nat.find e
  have d : i ≤ a.length := Nat.find_min' e (by simpa using h)
  refine ⟨i,d,Nat.find_spec e,?_,fun _ g => Nat.find_min' e g⟩
  by_cases z : i = 0
  · simp [z,span,sizes,emitted,width]
  have v : ¬x ≤ span (a.take (i-1)) := Nat.find_min e (show i-1 < i by omega)
  have w : i - 1 < a.length := by omega
  have t := extend (a.take (i-1)) (a.get ⟨i-1,w⟩)
  rw [List.get_eq_getElem,← List.take_succ_eq_append_getElem (by omega : i-1 < a.length),
    Nat.sub_add_cancel (by omega : 1 ≤ i)] at t
  omega

theorem Near.signal {a : Gaps} {x i k : ℕ} (s : Near a x i) (p : Mask k) :
    good k (a.take i) ≤ ((p.word a).take x).countP id + 1 ∧
    ((p.word a).take x).countP id ≤ good k (a.take i)+k+1 := by
  simpa only [List.take_append_drop] using p.approx (a.take i) (a.drop i) x s.le s.hi

def hits {k : ℕ} (p : Mask k) (a : Gaps) (x s : ℕ) :=
  (((p.word a).drop x).take s).countP id

theorem bracket (a : Gaps) {x s : ℕ} (h : x+s ≤ span a) :
    ∃ i n, i+n ≤ a.length ∧ s ≤ n+3 ∧
      s ≤ span (segment a i n)+3 ∧ span (segment a i n) ≤ s+4 ∧
      ∀ k (p : Mask k), good k (segment a i n) ≤ hits p a x s + k + 5 := by
  obtain ⟨i,b⟩ := near a (show x ≤ span a by omega)
  obtain ⟨j,c⟩ := near a h
  have l := b.first j ((Nat.le_add_right x s).trans c.le)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have f : a.take i ++ segment a i n = a.take (i+n) := List.take_add.symm
  have u := glue (a.take i) (segment a i n) 2
  rw [f] at u
  have z := ceiling (segment a i n)
  rw [size c.size] at z
  have := b.le
  have := b.hi
  have := c.le
  have := c.hi
  refine ⟨i,n,c.size,by omega,by omega,by omega,?_⟩
  intro k p
  have v := (glue (a.take i) (segment a i n) k).2.2
  rw [f] at v
  have e := (b.signal p).2
  have d := (c.signal p).1
  rw [List.take_add (i:=x) (j:=s),List.countP_append] at d
  unfold hits
  omega

end Columns

end
end HP3D.Profile.Runs
