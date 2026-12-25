module

public import CubicHP.StackTagBridge

/-! Bound each intermediate squaring by the actual root width and run the exact height search. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open Computability NPComplete.CookLevin CubicHP.Code
variable {U R : Type} {k : U → R} {x : U → Tape} {r g i : U → ℕ}

theorem width_eq (n : ℕ) : (encodeNat n).length - 1 = n.log2 := by
  by_cases h : n = 0
  · subst n; rfl
  have a := (width_nat n (n.log2+1)).mpr Nat.lt_log2_self
  have b : n.log2 < (encodeNat n).length :=
    lt_of_not_ge fun le => Nat.not_lt_of_ge (Nat.log2_self_le h) ((width_nat _ _).mp le)
  omega

theorem logTwo (a : Count k x g) : Count k x (fun u => (g u).log2) :=
  (Count.len a.binary).pred.congr fun _ => width_eq _

theorem scales (r : ℕ) : Monotone (scale r) :=
  monotone_nat_of_le_succ fun j => by rw [scale]; exact Nat.le_pow (by decide)

theorem scaleCount (a : Count k x r) (b : Count k x i)
    (h : Bounds k x (fun u => scale (r u) (i u))) :
    Count k x (fun u => scale (r u) (i u)) := by
  let s := fun u j => unary (scale (r u) j)
  apply Fast.fold (a := s) b a (h.range (fun u _ e => scales (r u) e))
  have z : Count _ _ (fun v : Visit i => scale (r v.1) v.2.val) :=
    Advance.state k x i s
  exact (z.pow 2).congr fun v => (scale.eq_2 ..).symm

theorem within {n m : U → ℕ} (h : Bounds k x n) (le : ∀ u, m u ≤ n u) : Bounds k x m := by
  intro q
  obtain ⟨P,e⟩ := h q
  exact ⟨P,fun u key => (le u).trans (e u key)⟩

theorem upper (a : Count k x r) (b : Count k x g) :
    Count k x (fun u => r u ^ 8 + (6*g u).log2 ^ 2) :=
  (a.pow 8).add ((logTwo ((Count.const _ _ 6).mul b)).pow 2)

theorem scaleAt (a : Count k x r) (b : Count k x g) (c : Count k x i)
    (e : ∀ u, i u ≤ height (r u) (g u)) :
    Count k x (fun u => scale (r u) (i u)) := by
  apply scaleCount a c
  apply within (upper a b).bound
  intro u
  exact (scales _ (e u)).trans ((Nat.le_pow (b := 4) (by decide)).trans (root_width _ _))

theorem monotone (r b : ℕ) : Monotone (search r b) :=
  monotone_nat_of_le_succ fun j => by rw [search]; split <;> omega

theorem short (r b j : ℕ) : search r b j ≤ j+1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [search]; split <;> omega

theorem heightCount (a : Count k x r) (b : Count k x g) :
    Count k x (fun u => height (r u) (g u)) := by
  let n := fun u => (6*g u).log2
  let s := fun u j => unary (search (r u) (n u) j)
  have l : Count k x n := logTwo ((Count.const k x 6).mul b)
  have bd : RangeBound k x n s :=
    l.succ.bound.range (fun u j h => (short _ _ j).trans (Nat.succ_le_succ h))
  apply Fast.fold (a := s) l (.const _ _ (unary 1)) bd
  have c : Count _ _ (fun v : Visit n => search (r v.1) (n v.1) v.2.val) :=
    Advance.state k x n s
  have sc := scaleAt (a.atStep (s := s) n) (b.atStep (s := s) n) c
    (fun v => monotone _ _ (Nat.le_of_lt_succ v.2.isLt))
  have lt := (l.atStep (s := s) n).succ.le (sc.pow 4)
  apply (Count.choose lt c c.succ).congr
  intro v
  simp only [search,decide_eq_true_eq,Nat.succ_le_iff,CubicHP.Code.bits]
  rfl

end CubicHP.Machine.Stack.Coding
