module

public import Ratio.Cost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Compile indexed concatenation, sums and bounded tests. The polynomial
for each piece is applied at the combined size of source and unary index. -/
@[expose] public section
namespace Ratio.Cost
open Ratio.Machine.Stack NPComplete.CookLevin Polynomial

variable {U : Type} {x : U → Bits} {n : U → ℕ}

def collect (f : ℕ → Bits) (n : ℕ) : Bits := (List.range n).flatMap f

@[simp] theorem collect_zero (f : ℕ → Bits) : collect f 0 = [] := rfl

theorem collect_step (f : ℕ → Bits) (n : ℕ) :
    collect f (n+1) = collect f n ++ f n := by
  simp [collect,List.range_succ]

theorem collect_length {f : ℕ → Bits} {m l : ℕ} (h : ∀ i < m, (f i).length ≤ l) :
    (collect f m).length ≤ m*l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [collect_step,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h _ (by omega))

theorem Num.collect (h : Num x n) {f : U → ℕ → Bits}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Writes w (fun v => f (g v) (j v))) :
    Writes x (fun u => Cost.collect (f u) (n u)) := by
  let a := fun u i => Cost.collect (f u) i
  apply Fast.fold (a := a) h (Fast.const _ _ [])
  · let inp := fun v : U × ℕ => pairBits (x v.1) (unary v.2)
    have inp_ok := Writes.input inp
    have ix : Num inp Prod.snd := inp_ok.second
    have elt := compute Prod.fst inp_ok.first ix
    obtain ⟨P,r⟩ := h.bound ()
    obtain ⟨Q,s⟩ := elt.size ()
    refine fun _ => ⟨P * Q.comp (C 2 * X + P + C 1),fun u _ i hi => ?_⟩
    rw [eval_mul,eval_comp,eval_add,eval_add,eval_mul,eval_C,eval_C,eval_X]
    have hi' := hi.trans (r u rfl)
    refine (collect_length (m := i) (f := f u) ?_).trans (Nat.mul_le_mul_right _ hi')
    intro j hj
    refine (s (u,j) rfl).trans (eval_mono_nat Q ?_)
    simp only [inp,pairBits_length,unary_length]
    omega
  · have src := Advance.source (fun _ => ()) x n a
    have ix : Num _ _ := Advance.index (fun _ => ()) x n a
    have st := Advance.state (fun _ => ()) x n a
    apply (st.append (compute Sigma.fst src ix)).congr
    intro v
    exact (collect_step _ _).symm

theorem collect_unary (f : ℕ → ℕ) (n : ℕ) :
    collect (fun i => unary (f i)) n = unary (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [collect_step,Finset.sum_range_succ,unary_add,ih]

theorem Num.sum (h : Num x n) {f : U → ℕ → ℕ}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Num w (fun v => f (g v) (j v))) :
    Num x (fun u => ∑ i ∈ Finset.range (n u), f u i) :=
  Fast.congr (h.collect (f := fun u i => unary (f u i)) compute) fun _ => collect_unary _ _

theorem Num.all (h : Num x n) {p : U → ℕ → Prop}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Test w (fun v => p (g v) (j v))) :
    Test x (fun u => ∀ i < n u, p u i) := by
  classical
  have b := h.sum (f := fun u i => if p u i then 0 else 1)
    (fun {_} g {_ _} src j => (compute g src j).cond (Num.lit _ 0) (Num.lit _ 1))
  apply (b.eq (Num.lit _ 0)).iff
  intro u
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

end Ratio.Cost
