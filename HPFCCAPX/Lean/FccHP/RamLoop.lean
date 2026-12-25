module

public import FccHP.RamRepeat

/-! Nesting preserves the outer variable binding even when two sums use the same index name. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

theorem shadow (l : Local r ρ e σ) (p : Frame r σ τ) (j : ℕ) (v : τ (r+1) = i) :
    Local (r+2) (Function.update ρ j (r+1)) (Function.update e j i) τ := by
  constructor
  · intro k
    have := l.below k
    rw [Function.update_apply]
    split <;> omega
  intro k
  by_cases h : k = j
  · subst k; simpa
  simp only [Function.update_of_ne h]
  exact (p _ (.inl (l.below k))).trans (l.value k)

theorem loop (j : ℕ) (hx : Compiles x) (hy : Compiles y) : Compiles (.loop j x y) := by
  intro u a B r ρ e σ h l lo hi hb
  rw [width] at hi
  let n := x.eval u a e
  let f := fun i => y.eval u a (Function.update e j i)
  have ve : (Term.loop j x y).eval u a e = total f n := Fin.sum_univ_eq_sum_range f _
  have c := ve.ge.trans ((Term.val_le _ _ _ _).trans hb)
  rw [Term.charge] at hb
  have tx : x.charge u a e ≤ B := by omega
  have b : n ≤ B := (Term.val_le _ _ _ _).trans tx
  have p := hx h (l.keep (Frame.refl r σ) (show r ≤ r+2 by omega)) (by omega) (by omega) tx
  let τ := (compile ρ (r+2) x).eval σ
  have g := p.frame.less (by omega : r ≤ r+2)
  have q : Run B r τ (repeatSum r (compile (Function.update ρ j (r+1)) (r+2) y))
      (total f n) := by
    refine sum_run h.big (by omega) p.value b c ?_
    intro i lt υ frame val
    have mem : (⟨i,lt⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    have v := Finset.single_le_sum (f := fun z : Fin n =>
      1 + (Term.loop j x y).eval u a e + y.charge u a (Function.update e j z.val))
      (fun _ _ => Nat.zero_le _) mem
    have le : y.charge u a (Function.update e j i) ≤ B := by
      change 1 + _ + y.charge u a (Function.update e j i) ≤ _ at v
      unfold n at v
      omega
    exact hy (h.keep (g.trans frame) lo) (shadow l (g.trans frame) j val)
      (by omega) (by omega) le
  rw [compile,ve]
  refine ⟨⟨p.bounded,q.bounded⟩,?_,?_⟩
  · rw [eval_seq]; exact g.trans q.frame
  rw [eval_seq]; exact q.value

theorem correct (z : Term) : Compiles z := by
  induction z with
  | num v => exact constant v
  | reg j => exact variable_reg j
  | len t => exact length t
  | bit t _ h => exact bit t h
  | op o _ _ g h => exact op o g h
  | loop j _ _ g h => exact loop j g h

end FccHP.Machine
