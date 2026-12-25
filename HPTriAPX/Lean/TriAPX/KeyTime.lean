module
public import TriAPX.RailBuild

/-! Turn the original core ranking into two finite sums, one for
active variables and the other for all 46 advances in each clause. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
open Formula

theorem keysBefore {v n : ℕ} (F : Formula v n) (c : F.Core) :
    (F.coreNumber c).val =
      (∑ j : Fin v, if j ∈ F.live ∧ j.val*(46*n+1) < F.key c then 1 else 0) +
      (∑ i : Fin n, ∑ t : Advance, if F.key (.inr (i,t)) < F.key c then 1 else 0) := by
  change (FiniteRank.earlier F.key c).card = _
  rw [FiniteRank.earlier,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  have e := F.live.sum_attach
    (fun j => if j.val*(46*n+1) < F.key c then (1 : ℕ) else 0)
  have b : F.live = univ.filter (fun j => j ∈ F.live) := by ext; simp
  rw [univ_eq_attach]
  refine e.trans ?_
  conv => lhs; arg 1; rw [b]
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by by_cases g : j ∈ F.live <;> simp [g]

theorem fixedSum {U R I : Type} {k : U → R} {x : U → Tape} (s : Finset I)
    (a : U → I → ℕ) (h : ∀ i, Count k x (fun u => a u i)) :
    Count k x (fun u => ∑ i ∈ s, a u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Count.const _ _ 0).congr fun _ => by simp
  | @insert i s e ih => exact ((h i).add ih).congr fun _ => (sum_insert e).symm

theorem Signed.fixed {U R I : Type} {k : U → R} {x : U → Tape} (s : Finset I)
    (a : U → I → ℤ) (h : ∀ i, Signed k x (fun u => a u i)) :
    Signed k x (fun u => ∑ i ∈ s, a u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Signed.const _ _ 0).congr fun _ => by simp
  | @insert i s e ih => exact ((h i).add ih).congr fun _ => (sum_insert e).symm

namespace Ready
variable {U R : Type} {k : U → R} {x : U → Tape} {v n : U → ℕ}
  {F : ∀ u, Formula (v u) (n u)} {i : ∀ u, Fin (n u)} (h : Ready k x F)
include h

theorem atLit (a : Count k x (fun u => (i u).val)) (j : Fin 3) :
    Fast k x (fun u => literal ((F u (i u)).atLit j)) := by
  have t := h.get i a
  fin_cases j
  · exact t.first
  · exact t.second.first
  exact t.second.second

theorem block : Count k x (fun u => 46*n u+1) := ((Count.const _ _ 46).mul h.len).succ

theorem adv (a : Count k x (fun u => (i u).val)) (t : Advance) :
    Count k x (fun u => (F u).key (.inr (i u,t))) := by
  have r : Count k x (fun u => ((F u).rootVar (i u) t.1.castSucc).val.val) :=
    (h.atLit (i := i) a t.1.castSucc).first
  exact (r.mul h.block).add (((((Count.const _ _ 46).mul a).add
    (.const _ _ (23*t.1.val))).add (.const _ _ t.2.val)).succ)

theorem centerKey (a : Count k x (fun u => (i u).val)) (t : Test) :
    Count k x (fun u => (F u).key ((F u).center (i u) t)) := by
  rcases t with j|p
  · have r : Count k x (fun u => ((F u).rootVar (i u) j).val.val) :=
      (h.atLit (i := i) a j).first
    exact (r.mul h.block).add (.const _ _ 0)
  exact h.adv (i := i) a p

end Ready
end TriAPX.Program
