module

public import CubicHP.StackCounts

/-! Rank and unrank arbitrary consecutive blocks, allowing empty blocks. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Amplify

theorem offset_test {d : ℕ} (w : Fin d → ℕ) (e : Σ i, Fin (w i)) (i : Fin d) :
    i = e.1 ↔ offset w i ≤ (finSigmaFinEquiv e).val ∧
      (finSigmaFinEquiv e).val < offset w i + w i := by
  have h : (finSigmaFinEquiv e).val = offset w e.1 + e.2.val := finSigmaFinEquiv_apply e
  constructor
  · rintro rfl
    have := e.2.isLt
    omega
  · rintro ⟨a,b⟩
    let j : Fin (w i) := ⟨(finSigmaFinEquiv e).val-offset w i, by omega⟩
    have eq : (⟨i,j⟩ : Σ i, Fin (w i)) = e := by
      apply finSigmaFinEquiv.injective
      apply Fin.ext
      rw [finSigmaFinEquiv_apply]
      exact Nat.add_sub_of_le a
    exact congrArg Sigma.fst eq

variable {U R : Type} {k : U → R} {x : U → Tape} {n : U → ℕ}
    {v : ∀ u, Fin (n u) → ℕ} {e : ∀ u, Σ i, Fin (v u i)}

theorem Counts.rank (a : Counts k x v)
    (i : Count k x (fun u => (e u).1.val)) (j : Count k x (fun u => (e u).2.val)) :
    Count k x (fun u => (finSigmaFinEquiv (e u)).val) :=
  ((a.offset (fun u => (e u).1) i).add j).congr fun u => (finSigmaFinEquiv_apply (e u)).symm

theorem Counts.split (a : Counts k x v)
    (c : Count k x (fun u => (finSigmaFinEquiv (e u)).val)) :
    Count k x (fun u => (e u).1.val) ∧ Count k x (fun u => (e u).2.val) := by
  have i : Count k x (fun u => (e u).1.val) := by
    apply Count.locate (fun u => Numbering.fin (n u)) (fun u => (e u).1) a.len
    intro W f z j src idx
    have b := a.take f src
    have off := b.offset j idx
    have size := b.get j idx
    have p : Count _ _ (fun w => (finSigmaFinEquiv (e (f w))).val) :=
      src.trans (c.pull f)
    apply ((off.le p).guard (p.succ.le (off.add size)) (.const _ _ [false])).congr
    intro w
    simp only [offset_test (v (f w)) (e (f w)) (j w),decide_eq_true_eq,Nat.succ_le_iff]
    split <;> simp_all only [true_and,false_and,decide_false]
  refine ⟨i,(c.sub (a.offset (fun u => (e u).1) i)).congr ?_⟩
  intro u
  rw [finSigmaFinEquiv_apply]
  exact Nat.add_sub_cancel_left _ _

end CubicHP.Machine.Stack
