module

public import SquareFold.MixedTable

/-! Choose a highest-charge list through length sixteen. The empty
list is allowed. The winner needs no promise about the input word. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Pair}

def pool (b : Board w) := (List.range 17).flatMap (table b)
def solve (b : Board w) := (pool b).argmin (fun L => -load L)

theorem pool_size (b : Board w) :
    (pool b).length ≤ 1 + 16*(4*((2*b.n.toNat)*(2*b.n.toNat))) := by
  have aux (k : ℕ) : ((List.range (k+1)).flatMap (table b)).length ≤
      1 + k*(4*((2*b.n.toNat)*(2*b.n.toNat))) := by
    induction k with
    | zero => simp [table]
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_singleton,Nat.succ_mul]
      have := table_size b k
      omega
  exact aux 16

theorem solve_some (b : Board w) : ∃ L, solve b = some L := by
  have e : [] ∈ pool b := List.mem_flatMap.mpr ⟨0,by decide,by simp [table]⟩
  cases h : solve b with
  | none =>
    rw [solve,List.argmin_eq_none] at h
    simp [h] at e
  | some L => exact ⟨L,rfl⟩

theorem solve_legal (h : solve b = some L) :
    L.length ≤ 16 ∧ (∀ m ∈ L, m.Valid b) ∧ L.Pairwise Pair.Before := by
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp (show L ∈ pool b from List.argmin_mem h)
  obtain ⟨len,rest⟩ := table_ok mem
  exact ⟨len.le.trans (Nat.le_of_lt_succ (List.mem_range.mp hk)),rest⟩

theorem solve_max (h : solve b = some L) {R : List Pair}
    (small : R.length ≤ 16) (good : ∀ m ∈ R, m.Valid b) (p : R.Pairwise Pair.Before) :
    load R ≤ load L := by
  obtain ⟨S,l,k,g,i,j⟩ := normalized good p
  obtain ⟨T,t,_,u⟩ := representative g i j
  have len := (table_ok t).1
  have e : T ∈ pool b := List.mem_flatMap.mpr ⟨S.length,List.mem_range.mpr (by omega),t⟩
  have mx : -load L ≤ -load T := List.le_of_mem_argmin (f := fun z => -load z) e h
  unfold load at *
  omega

def Low (b : Board w) (W : ℤ) :=
  ∀ L : List Pair, L.length ≤ 16 → (∀ m ∈ L, m.Valid b) →
    L.Pairwise Pair.Before → load L < 2*W

theorem witness (b : Board w) :
    ∃ f : Fold w, ∀ W : ℤ, (paid f b.sites:ℤ) < W → Low b W := by
  obtain ⟨L,h⟩ := solve_some b
  obtain ⟨_,a,c⟩ := solve_legal h
  obtain ⟨f,k⟩ := pay a c
  refine ⟨f,fun W low R len good p => ?_⟩
  have := solve_max h len good p
  omega

end SquareFold.Mixed
