module

public import FccHP.RamRead

/-! Keep the first operand below the scratch region for the second operand. -/
@[expose] public section
namespace FccHP.Machine
open Scan Format NPComplete.BoundedWhile NPComplete.RAMToTM
variable {u a : Data} {B r s i n : ℕ} {σ τ υ : Store} {e ρ : Env} {x y : Term}

theorem op (o : Op) (hx : Compiles x) (hy : Compiles y) : Compiles (.op o x y) := by
  intro u a B r ρ e σ h l lo hi hb
  have ve := (Term.val_le _ _ _ _).trans hb
  rw [Term.eval] at ve
  rw [width] at hi
  rw [Term.charge] at hb
  have tx : x.charge u a e ≤ B := by omega
  have p := hx h l lo (by omega) tx
  have q := hy (h.keep p.frame lo) (l.keep p.frame (show r ≤ r+1 by omega))
    (by omega) (by omega) (by omega)
  let τ := (compile ρ (r+1) y).eval ((compile ρ r x).eval σ)
  have a1 : τ r = x.eval u a e := (q.frame r (.inl (by omega))).trans p.value
  have a2 : τ (r+1) = y.eval u a e := q.value
  have g := binary_bound (σ := τ) (r := r) o h.big (by omega)
    (a1.le.trans ((Term.val_le _ _ _ _).trans tx)) (by rwa [a1,a2])
  have s := set (r := r) h.big (by omega) _ g
    ((binary_eq o _ _ τ).trans (congrArg₂ o.apply a1 a2))
  rw [compile]
  refine ⟨⟨p.bounded,q.bounded,s.bounded⟩,?_,?_⟩
  · rw [eval_seq,eval_seq]
    exact p.frame.trans ((q.frame.less (by omega : r ≤ r+1)).trans s.frame)
  rw [eval_seq,eval_seq]
  exact s.value

end FccHP.Machine
