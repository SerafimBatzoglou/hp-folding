module

public import SquareHP.MatchingScale

/-! A balanced list of triples, with repeats allowed. The three
    coordinate classes occupy disjoint blocks of token indices. -/
@[expose] public section
namespace SquareHP.Rails

structure Instance where
  s : Size
  X : ℕ → ℕ
  Y : ℕ → ℕ
  Z : ℕ → ℕ
  valid : ∀ k, k < s.m → X k < s.q ∧ Y k < s.q ∧ Z k < s.q

namespace Instance
variable (A : Instance)

def Feasible (M : Finset ℕ) :=
  (∀ i ∈ M, i < A.s.m) ∧ ∀ i ∈ M, ∀ j ∈ M, i ≠ j →
    A.X i ≠ A.X j ∧ A.Y i ≠ A.Y j ∧ A.Z i ≠ A.Z j

theorem empty_feasible : A.Feasible ∅ := by simp [Feasible]

def stock : Strip.Inventory ℕ where
  F := Finset.range A.s.m
  T := Finset.Ico A.s.m (A.s.m+3*A.s.q)
  C := Finset.Ico (A.s.m+3*A.s.q) (A.s.m+3*A.s.q+(A.s.m-A.s.q))
  x i := A.s.m+A.X i
  y i := A.s.m+A.s.q+A.Y i
  z i := A.s.m+2*A.s.q+A.Z i
  code i := (((i-A.s.m:ℕ):ℤ)+1)*A.s.tauZ
  Z := A.s.unitZ
  L := A.s.lambdaZ
  a := A.s.etaZ

variable {i j : ℕ}

theorem frame_iff : i ∈ A.stock.F ↔ i < A.s.m := Finset.mem_range

theorem token_iff : i ∈ A.stock.T ↔ A.s.m ≤ i ∧ i < A.s.m+3*A.s.q := Finset.mem_Ico

theorem cover_iff : i ∈ A.stock.C ↔ A.s.m+3*A.s.q ≤ i ∧ i < 2*A.s.m+2*A.s.q := by
  have := A.s.enough
  rw [stock]
  simp only [Finset.mem_Ico]
  omega

theorem index_iff : i ∈ A.stock.I ↔ i < 2*A.s.m+2*A.s.q := by
  simp only [Strip.Inventory.I,Finset.mem_union,A.frame_iff,A.token_iff,A.cover_iff]
  have := A.s.enough
  omega

theorem counts : A.stock.F.card = A.s.m ∧ A.stock.T.card = 3*A.s.q ∧
    A.stock.C.card+A.s.q = A.stock.F.card := by
  have := A.s.enough
  simp only [stock,Finset.card_range,Nat.card_Ico,true_and]
  omega

theorem tokens (h : i ∈ A.stock.F) :
    A.stock.x i ∈ A.stock.T ∧ A.stock.y i ∈ A.stock.T ∧ A.stock.z i ∈ A.stock.T := by
  have := A.valid i (A.frame_iff.mp h)
  simp only [stock,Finset.mem_Ico]
  omega

theorem different (h : i ∈ A.stock.F) :
    A.stock.x i ≠ A.stock.y i ∧ A.stock.x i ≠ A.stock.z i ∧ A.stock.y i ≠ A.stock.z i := by
  have := A.valid i (A.frame_iff.mp h)
  simp only [stock]
  omega

theorem feasible {M : Finset ℕ} (h : Strip.Occupancy.Matching A.stock.F A.stock.triple M) :
    A.Feasible M := by
  refine ⟨fun _ m => A.frame_iff.mp (h.1 m),?_⟩
  intro k a l b n
  have d : Disjoint (A.stock.triple k) (A.stock.triple l) := h.2 a b n
  have t := Finset.disjoint_left.mp d
  refine ⟨fun c => t (a := A.stock.x k) ?_ ?_,fun c => t (a := A.stock.y k) ?_ ?_,
    fun c => t (a := A.stock.z k) ?_ ?_⟩ <;> simp [Strip.Inventory.triple,stock,c]

end Instance
end SquareHP.Rails
