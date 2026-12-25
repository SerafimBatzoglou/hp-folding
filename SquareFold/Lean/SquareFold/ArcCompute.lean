module

public import SquareFold.ArcTurns

/-! Deterministic choices of the two cuts. Search over at most
length + 1 indices twice. No geometric oracle is needed. -/
@[expose] public section
namespace SquareFold.Alignment
open Match

def indexFor (m : ℕ) (test : ℕ → Bool) := ((List.range (m+1)).find? test).getD 0

theorem indexFor_ok {m : ℕ} {test : ℕ → Bool} (e : ∃ k ≤ m, test k) :
    test (indexFor m test) := by
  unfold indexFor
  cases h : (List.range (m+1)).find? test with
  | some k => exact List.find?_some h
  | none =>
    obtain ⟨i,l,p⟩ := e
    exact False.elim (List.find?_eq_none.mp h i (List.mem_range.mpr (by omega)) p)

def unroll (L : List Offer) :=
  L.rotate (indexFor L.length fun k => decide (inside jump (L.rotate k) ≤ 1))

def divide (L : List Offer) :=
  let M := unroll L
  let k := indexFor M.length fun i =>
    decide (inside jump (M.take i) = 0 ∧ inside jump (M.drop i) = 0)
  (M.take k,M.drop k)

variable {L : List Offer}

theorem unroll_ok (s : circuit jump L ≤ 2) : inside jump (unroll L) ≤ 1 := by
  obtain ⟨M,⟨k,rfl⟩,p⟩ := cut_first s
  unfold unroll
  apply of_decide_eq_true
  apply indexFor_ok (m := L.length) (test := fun i => decide (inside jump (L.rotate i) ≤ 1))
  by_cases h : L = []
  · exact ⟨0,Nat.zero_le _,by simp [h,inside]⟩
  refine ⟨k%L.length,(Nat.mod_lt _ (List.length_pos_iff.mpr h)).le,?_⟩
  simpa only [List.rotate_mod,decide_eq_true_eq] using p

theorem zero_of_intact {R : Offer → Offer → Prop} (h : L.IsChain (intact R jump)) :
    inside jump L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h
      rw [inside,a.2,ih b,zero_add]

theorem chain_true (L : List Offer) : L.IsChain (fun _ _ => True) :=
  List.isChain_iff_getElem.mpr fun _ _ => trivial

theorem cut_exists (s : inside jump L ≤ 1) :
    ∃ k ≤ L.length, decide (inside jump (L.take k) = 0 ∧ inside jump (L.drop k) = 0) := by
  obtain ⟨A,B,rfl,_,a,b⟩ :=
    cut_second (chain_true L) (fun x y _ => jump_nonneg x y) s
  refine ⟨A.length,by simp,?_⟩
  rw [List.take_left,List.drop_left]
  exact decide_eq_true ⟨zero_of_intact a,zero_of_intact b⟩

theorem divide_rotated (L : List Offer) : List.IsRotated L ((divide L).1++(divide L).2) := by
  simp only [divide,List.take_append_drop]
  exact ⟨_,rfl⟩

theorem no_crossings (n : ℤ) (h : inside jump L = 0) : L.IsChain (nested n) := by
  have e := inside_zero (chain_true L) (fun x y _ => jump_nonneg x y) h.le
  exact e.imp fun x y g => no_jump n x y g.2

theorem divide_nested (n : ℤ) (a : oneTurn left L) (b : oneTurn right L) :
    (divide L).1.IsChain (nested n) ∧ (divide L).2.IsChain (nested n) := by
  have p := indexFor_ok (cut_exists (unroll_ok (jump_budget a b)))
  have e := of_decide_eq_true p
  exact ⟨no_crossings n e.1,no_crossings n e.2⟩

end SquareFold.Alignment
