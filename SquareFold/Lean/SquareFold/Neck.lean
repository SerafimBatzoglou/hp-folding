module

public import SquareFold.Orbit

/-! A tree proving all canonical color orders. A terminal node can
refer to a whole spacing book or discard its prefix by rotation. -/
@[expose] public section
namespace SquareFold.Circle.Orbit
open Partial

variable {n m : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool}

inductive Neck (n : ℕ) where
  | use (b : Book n)
  | drop (a : Fin n)
  | fork (zero one : Neck n)

namespace Neck

def test (m : ℕ) : ℕ → ℕ → List ℕ → Neck n → Bool
  | k,r,l,use b => Book.test (Partial.request m 0 0) k r l b
  | k,r,l,drop a => prunes k r l a
  | k+1,r+1,l,fork z o => test m k (r+1) l z && test m k r (k::l) o
  | _,_,_,fork _ _ => false

theorem checked (v : valid m 0 c g) (big : 7 ≤ m) (canon : Canonical c)
    {k r : ℕ} (sz : k ≤ n) (rem : (remaining c k).card = r)
    {l : List ℕ} (acc : ∀ i : Fin n, i.val ∈ l ↔ k ≤ i.val ∧ c i = true)
    {b : Neck n} (ok : test m k r l b = true) : Wins m g := by
  induction b generalizing k r l with
  | use b =>
    rw [test] at ok
    have h := Book.checked v (Nat.zero_le _) sz rem acc ok
    rw [need,ite_eq_right (by omega)] at h
    exact h
  | drop a =>
    rw [test] at ok
    exact False.elim (prune canon rem acc ok)
  | fork z o left right =>
    cases k with
    | zero => cases r <;> simp [test] at ok
    | succ k =>
      cases r with
      | zero => simp [test] at ok
      | succ r =>
        rw [test,Bool.and_eq_true] at ok
        let a : Fin n := ⟨k,sz⟩
        have q : (remaining c (k+1)).card =
            (remaining c k).card + (if c a then 1 else 0) := rem_next c a
        by_cases h : c a = true
        · rw [ite_eq_left h] at q
          refine right (by omega) (by omega) ?_ ok.2
          intro i
          rw [List.mem_cons,acc]
          by_cases e : i.val=k
          · have eq : i=a := Fin.ext e
            simp [eq,h,show a.val=k from rfl]
          exact ⟨fun t => ⟨by omega,(t.resolve_left e).2⟩,
            fun t => Or.inr ⟨by omega,t.2⟩⟩
        rw [ite_eq_right h] at q
        refine left (by omega) (by omega) ?_ ok.1
        intro i
        rw [acc]
        exact and_congr_left fun ci => by
          have ne : i.val ≠ k := fun e => h ((congrArg c (show i=a from Fin.ext e)).symm.trans ci)
          omega

end Neck

def Batch (n m k r : ℕ) (l : List ℕ) :=
  ∃ b : Neck n, Neck.test m k r l b = true

theorem combine {k r : ℕ} {l : List ℕ}
    (z : Batch n m k (r+1) l) (o : Batch n m k r (k::l)) :
    Batch n m (k+1) (r+1) l := by
  obtain ⟨a,h⟩ := z
  obtain ⟨b,e⟩ := o
  exact ⟨.fork a b,by rw [Neck.test,Bool.and_eq_true]; exact ⟨h,e⟩⟩

theorem sufficient (big : 7 ≤ m) (all : Batch (2*m) m (2*m) m []) : Search.Covered m := by
  intro j ok n c g v _
  have ej := ok.2.2.2 big
  subst j
  have eq : n = 2*m := v.1
  subst n
  rw [need,ite_eq_right (by omega)]
  apply minimal _ v
  intro c g valid' canonical
  obtain ⟨b,h⟩ := all
  apply Neck.checked valid' big canonical le_rfl _ _ h
  · simpa only [remaining,Fin.isLt,true_and] using valid'.2.1
  · intro i
    simp [not_le_of_gt i.isLt]

end SquareFold.Circle.Orbit
