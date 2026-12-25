module

public import SquareFold.PriorCollision

/-! Each insertion may use a single flanking pair. Ordinary matches
pay only for incidences of the two units in their own column. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

variable {w : Word} {A B : Finset (Idx w)} {d : Disjoint A B} {h : units B < units A}
  {g : Gains}

def Allowed (A : Finset (Idx w)) (g : Gains) :=
  ∀ m, 0 < g m → m.insertion = false ∧ m.center-2 ∈ X (!m.centerLeft) A

theorem inserted_touch (a : Allowed A g) (v : Bool) (x y z : ℤ) :
    touches g ⟨v,x,y,true,true,z⟩ = bond x y := by
  have e : ¬ 0 < g ⟨v,x,y,true,true,z⟩ := fun h => Bool.noConfusion (a _ h).1
  simp [touches,useX,e,incidence]

theorem insert_bound {x y : ℤ} {p q : Option (Ending ℤ)} (s : Sides A B) (a : Allowed A g)
    (i : Cell.plain x p ∈ (reading d h false).cells)
    (j : Cell.plain y q ∈ (reading d h true).cells) (u : Bool) :
    zeroOpt (touches g) (insertEnd u x y p q) ≤ clash (X false A) x y := by
  have n : 0 ≤ clash (X false A) x y := by unfold clash; split <;> decide
  cases p with
  | none => exact n
  | some p =>
    cases q with
    | none => exact n
    | some q =>
      rw [insertEnd]
      split
      · split
        · obtain ⟨e,t⟩ := unequal (rev := false) s i j (by assumption)
          rw [zeroOpt,Option.map_some,Option.getD_some,inserted_touch a,bond]
          split
          · rw [collision i j (by omega)]
          exact n
        exact n
      split
      · obtain ⟨e,t⟩ := unequal (rev := true) s j i (by assumption)
        rw [zeroOpt,Option.map_some,Option.getD_some,inserted_touch a,bond]
        split
        · rw [collision i j (by omega)]
        exact n
      exact n

theorem basic_touch (a : Allowed A g) (v : Bool) {x : ℤ} (y z : ℤ)
    (i : x ∈ tips (X (!v) A)) :
    touches g ⟨v,x,y,single (X v B) y,false,z⟩ ≤ unitEdges (X (!v) A) (X v B) x y := by
  unfold touches unitEdges bothSites
  apply add_le_add_right
  split
  · rename_i e
    have m : x-2 ∈ X (!v) A := (a _ (of_decide_eq_true e)).2
    have k : x-2 ∈ pairs (X (!v) A) := by
      apply (criterion _ _).mpr
      rw [sub_add_cancel]
      exact ⟨m,Finset.mem_sdiff.mp i⟩
    rw [ite_eq_left k]
  split
  · exact incidence_nonneg _ _ _
  exact le_rfl

theorem usage (s : Sides A B) (a : Allowed A g) {x y : Cell ℤ ℤ}
    (l : x ∈ (reading d h false).cells) (r : y ∈ (reading d h true).cells) (u : Bool) :
    zeroOpt (touches g) (emit (reading d h false).single (reading d h true).single u x y) ≤
      wholeCost (X false A) (X true B) x y + wholeCost (X true A) (X false B) y x +
        extraCost (X false A) x y := by
  have m := ordinary_nonneg (X false A) (X true B) x y
  have n := ordinary_nonneg (X true A) (X false B) y x
  have e := extra_nonneg (X false A) x y
  have f := cell_x l
  have t := cell_x r
  cases x with
  | plain x p =>
    cases y with
    | plain y q =>
      exact (insert_bound s a l r u).trans (le_add_of_nonneg_left (add_nonneg m n))
    | marked y b j =>
      apply le_trans _ ((le_add_of_nonneg_right n).trans (le_add_of_nonneg_right e))
      exact basic_touch (B := B) a true b _ f
  | marked x b i =>
    cases y with
    | plain y q =>
      apply le_trans _ ((le_add_of_nonneg_left m).trans (le_add_of_nonneg_right e))
      exact basic_touch (B := B) a false b _ t
    | marked y c j =>
      rw [emit]
      split
      · apply le_trans _ ((le_add_of_nonneg_right n).trans (le_add_of_nonneg_right e))
        exact basic_touch (B := B) a true c _ f
      apply le_trans _ ((le_add_of_nonneg_left m).trans (le_add_of_nonneg_right e))
      exact basic_touch (B := B) a false b _ t

theorem cap_sum (d : Disjoint A B) (h : units B < units A) (s : Sides A B)
    (a : Allowed A g) (u : Bool) :
    total d h u (touches g) ≤ 2*((edges A B).card:ℤ) + ((A.card:ℤ)-units A) := by
  have l := ordinary_sum d h false
  have r := ordinary_sum d h true
  simp only [Bool.not_true,Bool.not_false] at l r
  rw [cross_swap] at r
  have b := add_le_add (add_le_add l.le r.le) (extra_sum d h)
  rw [← cross_add,← cross_add,← two_mul] at b
  rw [total_eq]
  exact le_trans (tally_mono fun x i => tally_mono fun y j => usage s a i j u) b

end SquareFold.Prior
