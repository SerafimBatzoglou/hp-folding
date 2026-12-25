module
public import TriAPX.DiskScan

/-! Give each candidate a numeric rank. The recursion on the
enumeration makes the first letter the most significant digit. -/
@[expose] public section
namespace TriAPX.Code
open CubicHP.Amplify

def lex (r n : ℕ) : Numbering (Fin n → Fin r) :=
  ⟨r^n, (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv⟩

def serial {r n : ℕ} (f : Fin n → Fin r) := ((lex r n).idx f).val

variable {r n : ℕ}

theorem serial_bound (f : Fin n → Fin r) : serial f < r^n :=
  ((lex r n).idx f).isLt

theorem digit_at (f : Fin n → Fin r) (i : Fin n) :
    serial f / r^(n-(i.val+1)) % r = (f i).val := by
  have h := congrArg (fun g : Fin n → Fin r => (g i.rev).val)
    (finFunctionFinEquiv.symm_apply_apply (fun j : Fin n => f j.rev))
  rw [Fin.rev_rev] at h
  exact h

theorem serial_sum (f : Fin n → Fin r) :
    serial f = ∑ i : Fin n, (f i.rev).val * r^i.val := rfl

theorem serial_cons (a : Fin r) (f : Fin n → Fin r) :
    serial (Fin.cons (α := fun _ => Fin r) a f) = serial f + a.val*r^n := by
  rw [serial_sum,Fin.sum_univ_castSucc,serial_sum]
  simp only [Fin.rev_castSucc,Fin.cons_succ,Fin.val_castSucc,
    Fin.rev_last,Fin.cons_zero,Fin.val_last]

theorem ordered (r n : ℕ) :
    (enumerate r n).Pairwise (fun f g => serial f < serial g) := by
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate,List.pairwise_flatMap]
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact ih.imp (fun {f g} h => by rw [serial_cons,serial_cons]; omega)
    have t : (List.finRange r).Pairwise (fun a b => a.val < b.val) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj h
      rw [List.getElem_finRange,List.getElem_finRange]
      exact h
    apply t.imp
    intro a b lt x hx y hy
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
    have l := Nat.mul_le_mul_right (r^n) lt
    rw [Nat.succ_mul] at l
    rw [serial_cons,serial_cons]
    have := serial_bound f
    omega

theorem first_le {p : Tile n → Prop} [DecidablePred p] {x : Tile n} (ok : p x) :
    serial (first p) ≤ serial x := by
  unfold first
  cases hit : (enumerate q n).find? (fun y => decide (p y)) with
  | none => exact (List.find?_eq_none.mp hit x (complete x) (decide_eq_true ok)).elim
  | some a =>
    change serial a ≤ _
    obtain ⟨_,l,t,e,reject⟩ := List.find?_eq_some_iff_append.mp hit
    have m := complete x
    have g := ordered q n
    rw [e,List.mem_append,List.mem_cons] at m
    rw [e,List.pairwise_append,List.pairwise_cons] at g
    rcases m with m|rfl|m
    · have := reject _ m
      simp [ok] at this
    · exact le_rfl
    exact (g.2.1.1 x m).le

theorem first_iff {p : Tile n → Prop} [DecidablePred p] (ok : ∃ x, p x) (f : Tile n) :
    f = first p ↔ p f ∧ ∀ g, p g → serial f ≤ serial g := by
  constructor
  · rintro rfl
    exact ⟨first_spec ok,fun _ t => first_le t⟩
  rintro ⟨h,g⟩
  exact (lex q n).idx.injective (Fin.ext (le_antisymm (g _ (first_spec ok)) (first_le h)))

end TriAPX.Code
