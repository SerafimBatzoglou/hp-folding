module

public import CubicHP.Normalizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Construct an invertible routing of all occurrence ports, with an explicit inverse scan. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify
section
variable {X : Type} [DecidableEq X] (e : Numbering X) (f : X → X)

def scan (y : X) : X :=
  ((List.ofFn e.idx.symm).find? (fun x => decide (f x = y))).getD y

theorem inverse (inj : Function.Injective f) (x : X) : scan e f (f x) = x := by
  unfold scan
  cases h : (List.ofFn e.idx.symm).find? (fun a => decide (f a = f x)) with
  | none =>
    exact (List.find?_eq_none.mp h x (List.mem_ofFn.mpr (e.idx.symm.surjective x))
      (by simp)).elim
  | some a =>
    have e := List.find?_some h
    exact inj (of_decide_eq_true e)

def permutation (inj : Function.Injective f) : Equiv.Perm X where
  toFun := f
  invFun := scan e f
  left_inv := inverse e f inj
  right_inv y := by
    have fin : Finite X := Finite.of_equiv _ e.idx.symm
    obtain ⟨x,h⟩ := Finite.surjective_of_injective inj y
    rw [← h,inverse e f inj]

end

open Clause Expansion
variable {l m d : ℕ} (F : Formula l m) (f : ∀ k, Port k d → Port k d)

def port (x : Occ l) (a : Fin d) : Occ l × Fin d :=
  let v := F.var x
  let i := (numbering F v).symm ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let z := f _ (i,a)
  (point F v z.1,z.2)

theorem port_at (v : Fin m) (i : Fin (fiber F v).card) (a : Fin d) :
    port F f (point F v i) a =
      (point F v (f _ (i,a)).1,(f _ (i,a)).2) := by
  suffices h : ∀ (w : Fin m) (e : F.var (point F v i) = w),
      let z := f _ ((numbering F w).symm
        ⟨point F v i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩,a)
      (point F w z.1,z.2) = (point F v (f _ (i,a)).1,(f _ (i,a)).2) from h _ rfl
  intro w e
  have eq : v = w := (owner F v i).symm.trans e
  cases eq
  simp [point]

theorem port_inj (inj : ∀ k, Function.Injective (f k)) :
    Function.Injective (fun x : Occ l × Fin d => port F f x.1 x.2) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  change port F f x a = port F f y b at h
  have owns (z : Occ l) (i) : F.var (port F f z i).1 = F.var z := owner F _ _
  have e := (owns x a).symm.trans ((congrArg (fun z => F.var z.1) h).trans (owns y b))
  generalize ev : F.var y = v at e
  obtain ⟨i,hi⟩ := covered F x e
  obtain ⟨j,hj⟩ := covered F y ev
  rw [← hi,← hj,port_at,port_at] at h
  have z := inj _ (Prod.ext (distinct _ _ (congrArg Prod.fst h)) (congrArg (Prod.snd (α := Occ l)) h) :
    f _ (i,a) = f _ (j,b))
  rw [← hi,← hj]
  cases z
  rfl

end CubicHP.Normalize
