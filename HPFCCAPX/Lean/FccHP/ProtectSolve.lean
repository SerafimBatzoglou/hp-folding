module

public import FccHP.ProtectPivot

/-! A deterministic linear solver on consistent inputs. It always
returns a vector. The caller can verify the candidate on arbitrary inputs. -/
@[expose] public section
namespace FccHP.Protect
namespace Linear
variable {K I : Type} [Field K]

variable [Fintype I] [DecidableEq I] {n : ℕ} {x : I → K} {a b : Row K I} {i : I}

variable [DecidableEq K]

def pivot (index : Fin n ≃ I) (a : Row K I) :=
  (List.ofFn index).find? (fun j => decide (a.coeff j ≠ 0))

def loop (index : Fin n ≃ I) : ℕ → List (Row K I) → _root_.Vector K n
  | 0, _ => tab index (fun _ => 0)
  | _+1, [] => tab index (fun _ => 0)
  | k+1, r::rs =>
    match pivot index r with
    | none => loop index k rs
    | some j =>
      let prev := loop index k (rs.map (eliminate index r j))
      tab index (repair index r j (fetch index prev))

def solve (index : Fin n ≃ I) (L : List (Row K I)) := fetch index (loop index L.length L)

def Solution (L : List (Row K I)) (x : I → K) := ∀ r ∈ L, Holds r x

omit [DecidableEq I] in
theorem empty_row (index : Fin n ≃ I) (h : pivot index a = none) (ha : Holds a x) (y : I → K) :
    Holds a y := by
  have e (j : I) : a.coeff j = 0 := by
    have eq := List.find?_eq_none.mp h j (List.mem_ofFn.mpr (index.surjective j))
    simpa using eq
  simpa [Holds,plug,e] using ha

theorem loop_ok (index : Fin n ≃ I) (k : ℕ) (L : List (Row K I)) (len : L.length ≤ k)
    (ok : Solution L x) : Solution L (fetch index (loop index k L)) := by
  induction k generalizing L with
  | zero =>
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Solution]
  | succ k ih =>
    cases L with
    | nil => simp [Solution]
    | cons r rs =>
      have l : rs.length ≤ k := by simpa using len
      have hr := ok r List.mem_cons_self
      have tail : Solution rs x := fun a h => ok a (List.mem_cons_of_mem _ h)
      rw [loop]
      cases e : pivot index r with
      | none =>
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact empty_row index e hr _
        exact ih rs l tail _ h
      | some j =>
        change Solution _ (fetch _ (tab _ _))
        rw [tab_eq]
        have hn : r.coeff j ≠ 0 := by
          have found := List.find?_some e
          simpa using found
        let L' := rs.map (eliminate index r j)
        have feasible : Solution L' x := by
          intro a h
          obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
          exact (eliminate_iff index hr j a).mpr (tail a m)
        have y := ih L' (by simpa [L'] using l) feasible
        intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact repaired index hn _
        exact retained index hn (y _ (List.mem_map.mpr ⟨a,h,rfl⟩))

theorem solve_ok (index : Fin n ≃ I) {L : List (Row K I)} (ok : Solution L x) :
    Solution L (solve index L) := loop_ok index _ L le_rfl ok

end Linear

end FccHP.Protect
