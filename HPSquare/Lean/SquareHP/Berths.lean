module

public import SquareHP.PassScale

/-! Address every top object by its source label. Its host is a frame
    and its ideal horizontal berth is a half-open range of frame
    squares. This description works for arbitrary slot permutations. -/
@[expose] public section
namespace SquareHP.Rails.Instance

variable (A : Instance) {i j : ℕ}

def objects := A.stock.T ∪ A.stock.C

theorem object_iff : i ∈ A.objects ↔ A.s.m ≤ i ∧ i < A.s.m+A.s.objectCount := by
  have := A.s.enough
  simp only [objects,Finset.mem_union,A.token_iff,A.cover_iff,Size.objectCount]
  omega

theorem object_cover (h : i ∈ A.objects) (no : i ∉ A.stock.T) : i ∈ A.stock.C :=
  (Finset.mem_union.mp h).resolve_left no

theorem frame_disjoint (h : i ∈ A.objects) : i ∉ A.stock.F := A.fixed.outside h

def well (f k : ℕ) := if k = A.stock.x f then 1 else if k = A.stock.y f then 4 else 7

theorem well_choice {f k : ℕ} (h : k ∈ A.stock.triple f) :
    (A.well f k = 1 ∧ k = A.stock.x f) ∨ (A.well f k = 4 ∧ k = A.stock.y f) ∨
    (A.well f k = 7 ∧ k = A.stock.z f) := by
  simp only [Strip.Inventory.triple,Finset.mem_insert,Finset.mem_singleton] at h
  unfold well
  split_ifs <;> tauto

namespace Assignment
variable {A} (P : A.Assignment)

def host (i : ℕ) :=
  if h : i ∈ A.stock.C then (P.cover ⟨i,h⟩).val else (P.place i).1

def label (i : ℕ) := (P.place i).2

def fromBar (i : ℕ) :=
  if i ∈ A.stock.T then A.well (P.host i) (P.label i) else 1

def toBar (i : ℕ) := if i ∈ A.stock.T then P.fromBar i+2 else 9

theorem token_host (h : i ∈ A.stock.T) :
    P.host i = (P.place i).1 ∧ P.host i ∈ P.chosen ∧ P.label i ∈ A.stock.triple (P.host i) := by
  have u : i ∉ A.stock.C := Finset.disjoint_left.mp A.fixed.types h
  rw [host,dite_eq_right u]
  exact ⟨rfl,A.slot_iff.mp (P.slot h)⟩

theorem cover_host (h : i ∈ A.stock.C) :
    P.host i ∈ A.stock.F ∧ P.host i ∉ P.chosen := by
  rw [host,dite_eq_left h]
  exact Finset.mem_sdiff.mp (P.cover ⟨i,h⟩).property

theorem host_frame (h : i ∈ A.objects) : P.host i ∈ A.stock.F := by
  rcases Finset.mem_union.mp h with a|b
  · exact P.sub (P.token_host a).2.1
  exact (P.cover_host b).1

theorem well_id (h : i ∈ A.stock.T) :
    (P.fromBar i = 1 ∧ P.label i = A.stock.x (P.host i)) ∨
    (P.fromBar i = 4 ∧ P.label i = A.stock.y (P.host i)) ∨
    (P.fromBar i = 7 ∧ P.label i = A.stock.z (P.host i)) := by
  rw [fromBar,ite_eq_left h]
  exact A.well_choice (P.token_host h).2.2

theorem bar_range (i : ℕ) :
    1 ≤ P.fromBar i ∧ P.fromBar i < P.toBar i ∧ P.toBar i ≤ 9 := by
  unfold toBar fromBar well
  split_ifs <;> omega

theorem one_host (h : i ∈ A.objects) (u : j ∈ A.objects) (ne : i ≠ j)
    (eq : P.host i = P.host j) : i ∈ A.stock.T ∧ j ∈ A.stock.T := by
  by_cases a : i ∈ A.stock.T
  · refine ⟨a,?_⟩
    by_contra b
    exact (P.cover_host (A.object_cover u b)).2 (eq ▸ (P.token_host a).2.1)
  have m := A.object_cover h a
  by_cases b : j ∈ A.stock.T
  · exact ((P.cover_host m).2 (eq.symm ▸ (P.token_host b).2.1)).elim
  rw [host,host,dite_eq_left m,dite_eq_left (A.object_cover u b)] at eq
  exact (ne (congrArg Subtype.val (P.cover.injective (Subtype.ext eq)))).elim

end Assignment
end SquareHP.Rails.Instance
