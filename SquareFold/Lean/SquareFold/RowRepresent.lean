module

public import SquareFold.RowCode

/-! Polynomially many codes suffice for every row when the number
of crossings is bounded. Extend a partial representation to the
right by adding an instruction only at a potential change. -/
@[expose] public section
namespace SquareFold.Sweep.Code
open SquareHP

variable {n k m : ℕ} {f : Fin n → Ink} {s : Finset (Fin n)}

theorem initial (bound : ∀ i, (f i).offset ≤ 3*n)
    (b : m < n) (space : s.card < k)
    (change : ∀ i j : Fin n, j.val ≤ m → i.val+1 = j.val → j ∉ s → f i = f j) :
    ∃ z, z < base n ^ k ∧
      (∀ i : Fin n, i.val ≤ m → run n k z i.val = f i) ∧
      ∀ i, m ≤ i → run n k z i = f ⟨m,b⟩ := by
  induction m generalizing s k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨push n 0 (f ⟨0,b⟩) 0,push_lt (Nat.zero_le _) (bound _) (Nat.pow_pos (pos n)),?_,?_⟩
      · intro i u
        have e : i = ⟨0,b⟩ := Fin.ext (by simp; omega)
        rw [e,run_push (Nat.zero_le _) (bound _),ite_eq_left (Nat.zero_le _)]
      intro i _
      rw [run_push (Nat.zero_le _) (bound _),ite_eq_left (Nat.zero_le _)]
  | succ m ih =>
    have a : m < n := by omega
    let j : Fin n := ⟨m+1,b⟩
    by_cases member : j ∈ s
    · cases k with
      | zero => omega
      | succ k =>
        have h : (s.erase j).card < k := by
          have := Finset.card_pos.mpr ⟨j,member⟩
          rw [Finset.card_erase_of_mem member]
          omega
        obtain ⟨z,sz,early,_⟩ := ih a h (by
          intro i l le eq notin
          apply change _ _ (by omega) eq
          intro mem
          have ne : l ≠ j := by intro e; rw [e] at le; simp [j] at le
          exact notin (Finset.mem_erase.mpr ⟨ne,mem⟩))
        refine ⟨push n (m+1) (f j) z,push_lt b.le (bound _) sz,?_,?_⟩
        · intro i le
          rw [run_push b.le (bound _)]
          split
          · exact congrArg f (show j = i from Fin.ext (by simp [j]; omega))
          exact early i (by omega)
        intro i le
        rw [run_push b.le (bound _),ite_eq_left le]
    obtain ⟨z,sz,early,last⟩ := ih a space (fun i l le => change i l (by omega))
    have same := change ⟨m,a⟩ j le_rfl rfl member
    refine ⟨z,sz,?_,fun i le => (last i (by omega)).trans same⟩
    intro i le
    by_cases u : i.val ≤ m
    · exact early i u
    have e : i = j := Fin.ext (by simp [j]; omega)
    exact (last _ (by omega)).trans (same.trans (congrArg f e.symm))

theorem represent {w : Word} {p : Idx w → ℕ × ℕ} {K : ℕ}
    (a : Inside p) (h : legal w (sites p)) (t : Thin (sites p) K) (y : ℕ) :
    ∃ z, z < size w K ∧ row w K z = read p y := by
  obtain ⟨s,b,c⟩ := t.breaks h y
  by_cases e : 0 < w.length
  · have d : w.length-1 < w.length := by omega
    obtain ⟨z,sz,v,_⟩ := initial (ink_bound a y) d (show s.card < 2*K+1 by omega)
      (fun i j _ => c i j)
    refine ⟨z,sz,?_⟩
    funext i
    rw [row,v i (by omega),ink_exact]
  refine ⟨0,Nat.pow_pos (pos _),?_⟩
  funext i
  exact False.elim (e (Nat.zero_lt_of_lt i.isLt))

end SquareFold.Sweep.Code
