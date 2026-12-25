module

public import HP3D.StripScore

/-! A ticket accounts for an even pair of moves including the outgoing bridge. The bounds apply to any row catalogue with one to six levels per pair. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


structure Ticket where
  word : Gaps
  layers : ℕ
  amount : ℕ
  nonempty : 0 < word.length
  lower : 0 < layers
  upper : layers ≤ 6

namespace Ticket
abbrev Book := List Ticket
def read (l : Book) := l.flatMap word
def levels (l : Book) := (l.map layers).sum
def income (l : Book) := (l.map amount).sum

@[simp] theorem read_append (u v : Book) : read (u++v) = read u ++ read v := by
  simp [read]

@[simp] theorem levels_append (u v : Book) : levels (u++v) = levels u + levels v := by
  simp [levels]

@[simp] theorem income_append (u v : Book) : income (u++v) = income u + income v := by
  simp [income]

theorem bounds (l : Book) :
    l.length ≤ (read l).length ∧ l.length ≤ levels l ∧ levels l ≤ 6*l.length := by
  induction l with
  | nil => simp [levels]
  | cons t l ih =>
    have := t.nonempty
    have := t.lower
    have := t.upper
    simp [read,levels] at ih ⊢
    omega

theorem limit {l : Book} {D : ℕ} (h : ∀ t ∈ l, t.amount ≤ D) :
    income l ≤ D*l.length := by
  induction l with
  | nil => simp [income]
  | cons t l ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    simp [income,Nat.mul_add] at ih ⊢
    omega

theorem split (l : Book) (k : ℕ) (e : k ≤ levels l) :
    ∃ a b : Book, l = a++b ∧ k ≤ levels a ∧ levels a ≤ k+5 := by
  induction l generalizing k with
  | nil =>
    exact ⟨[],[],rfl,e,by simp [levels]⟩
  | cons t l ih =>
    by_cases z : k = 0
    · exact ⟨[],_,List.nil_append _ |>.symm,by simp [z,levels]⟩
    have c : levels (t::l) = t.layers+levels l := by simp [levels]
    by_cases v : k ≤ t.layers
    · exact ⟨[t],l,rfl,by simp [levels]; have := t.upper; omega⟩
    obtain ⟨a,b,q,i,j⟩ := ih (k-t.layers) (by omega)
    refine ⟨t::a,b,by rw [q,List.cons_append],?_⟩
    rw [show levels (t::a)=t.layers+levels a by simp [levels]]
    omega

end Ticket

end HP3D.Profile.Runs.Strip
