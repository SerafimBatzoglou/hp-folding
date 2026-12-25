module

public import CubicHP.LinearRow

/-! Deterministic elimination on the supplied order of columns.
    The output satisfies every row whenever the system is consistent. -/
@[expose] public section
namespace CubicHP.Linear

variable {V F : Type} [Fintype V] [DecidableEq V] [Field F] [DecidableEq F]
  {n : ℕ} (order : V ≃ Fin n)

def solve : List V → List (Row V F) → Table V F
  | [],_ => ⟨fun _ => 0⟩
  | i::is,rs =>
    match rs.find? (fun p => decide (p.a i ≠ 0)) with
    | none => solve is rs
    | some p =>
      let rows := rs.map (fun r => reduce order p r i)
      store order (adjust p i (solve is rows).get)

theorem valid (cols : List V) (rs : List (Row V F)) (x : V → F)
    (consistent : ∀ r ∈ rs, Holds r x)
    (support : ∀ r ∈ rs, ∀ j, j ∉ cols → r.a j = 0) :
    ∀ r ∈ rs, Holds r (solve order cols rs).get := by
  induction cols generalizing rs with
  | nil =>
    intro r hr
    have same (y : V → F) : value r y = 0 := by
      unfold value
      exact Finset.sum_eq_zero (fun j _ => by rw [support r hr j (by simp),zero_mul])
    exact (same _).trans ((same _).symm.trans (consistent _ hr))
  | cons i is ih =>
    intro r hr
    rw [solve]
    split
    · rename_i none
      refine ih rs consistent ?_ r hr
      intro q hq j absent
      by_cases h : j = i
      · subst j
        simpa using List.find?_eq_none.mp none q hq
      · exact support _ hq _ (by simp [h,absent])
    · rename_i p hit
      have hp := List.mem_of_find?_eq_some hit
      have nz : p.a i ≠ 0 := by simpa using List.find?_some hit
      let rows := rs.map fun q => reduce order p q i
      have ok : ∀ q ∈ rows, Holds q x := by
        intro a ha
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
        exact reduce_holds order p q i (consistent _ hp) (consistent _ hq)
      have left : ∀ q ∈ rows, ∀ j, j ∉ is → q.a j = 0 := by
        intro a ha j absent
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
        by_cases h : j = i
        · subst j
          exact vanish ..
        · have m : j ∉ i::is := by simp [h,absent]
          simp [reduce,store_eq,support _ hp _ m,support _ hq _ m]
      have eq := ih rows ok left (reduce order p r i) (List.mem_map.mpr ⟨_,hr,rfl⟩)
      rw [store_eq]
      exact recover order p r i nz (pivot_ok p i _ nz) (stable p _ i (vanish ..) eq)

def solution (rs : List (Row V F)) :=
  solve order (List.ofFn order.symm) rs

theorem solves (rs : List (Row V F)) (x : V → F) (ok : ∀ r ∈ rs, Holds r x) :
    ∀ r ∈ rs, Holds r (solution order rs).get :=
  valid order _ rs x ok (fun _ _ j absent =>
    False.elim (absent (List.mem_ofFn.mpr (order.symm.surjective j))))

end CubicHP.Linear
