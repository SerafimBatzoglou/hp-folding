module

public import SquareFold.AlignProduct

/-! Reserve two half contacts for each actual backbone edge of an
ordinary match. End insertions must be realized without a deduction. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def edgesUsed (m : Match ℤ ℤ) :=
  if m.insertion then 0 else incidence m.center m.tip m.singleton

def adjustedPrice (m : Match ℤ ℤ) := m.charge - 2*edgesUsed m

theorem inserted_zero_budget (u : Bool) (x y : ℤ) (a b : Option (Ending ℤ)) :
    zeroOpt edgesUsed (insertEnd u x y a b) = 0 := by
  cases a with
  | none => rfl
  | some _ =>
    cases b with
    | none => rfl
    | some _ =>
      simp only [insertEnd]
      split_ifs <;> rfl

theorem usage (sa sb : ℤ → Bool) (u : Bool) (x y : Cell ℤ ℤ) :
    zeroOpt edgesUsed (emit sa sb u x y) ≤ outgoing sb x y + outgoing sa y x := by
  cases x with
  | plain x p =>
    cases y with
    | plain y q =>
      rw [emit,inserted_zero_budget]
      exact le_rfl
    | marked y b j =>
      exact le_add_of_nonneg_right (outgoing_nonneg sa _ _)
  | marked x a i =>
    cases y with
    | plain y q =>
      exact le_add_of_nonneg_left (outgoing_nonneg sb _ _)
    | marked y b j =>
      rw [emit]
      split
      · exact le_add_of_nonneg_right (outgoing_nonneg sa _ _)
      exact le_add_of_nonneg_left (outgoing_nonneg sb _ _)

theorem row_usage (A B : Reading ℤ ℤ) (u : Bool) (e : A.a=B.a) :
    tally (List.range A.a) (fun k => tally (A.offers B u k) edgesUsed) ≤
      cross A.cells B.cells (outgoing B.single) + cross B.cells A.cells (outgoing A.single) := by
  rw [A.offer_sum _ _ e,cross_swap B.cells A.cells,← cross_add]
  exact tally_mono fun _ _ => tally_mono fun _ _ => usage _ _ _ _ _

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

def plan (u : Bool) (k : ℕ) := (reading d h false).offers (reading d h true) u k

theorem edge_budget (u : Bool) :
    tally (List.range (units A)) (fun k => tally (plan d h u k) edgesUsed) ≤
      2*((edges (centers A) B).card:ℤ) := by
  have a := (parameters d h false).1
  have b := (parameters d h true).1
  have q := row_usage (reading d h false) (reading d h true) u (a.trans b.symm)
  have l := reading_edges d h false
  have r := reading_edges d h true
  simp only [Bool.not_false,Bool.not_true] at l r
  rw [l,r,a,← two_mul] at q
  exact q

theorem total_due (u : Bool) :
    directions d h u = tally (List.range (units A)) (fun k => tally (plan d h u k) Match.charge) := by
  have a := (parameters d h false).1
  have b := (parameters d h true).1
  rw [directions,Reading.adjusted_eq _ _ _ (a.trans b.symm),a]
  rfl

theorem from_lists {u : Bool} {v : ℤ}
    (bound : ∀ k < units A, tally (plan d h u k) adjustedPrice ≤ 2*(2*v+1)) :
    Bound d h v := by
  have sum : tally (List.range (units A)) (fun k => tally (plan d h u k) adjustedPrice) ≤
      tally (List.range (units A)) (fun _ => 2*(2*v+1)) :=
    tally_mono fun k hk => bound k (List.mem_range.mp hk)
  rw [tally_const,List.length_range] at sum
  change tally _ (fun k => tally (plan d h u k) (fun m => m.charge - 2*edgesUsed m)) ≤ _ at sum
  simp only [tally_sub,tally_mul_left] at sum
  refine ⟨u,?_⟩
  rw [total_due]
  linarith only [sum,edge_budget d h u]

end SquareFold.Alignment
