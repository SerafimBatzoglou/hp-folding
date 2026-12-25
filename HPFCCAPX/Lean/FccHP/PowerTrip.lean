module

public import FccHP.MixPath

/-! Read the reverse port of every step, in reverse chronological order. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I))

def trip : (k : ℕ) → X × Path I k → X × Path I k
  | 0, w => w
  | k+1, (x,p) =>
    let e := P (x,p 0)
    let y := trip k (e.1,fun i => p i.succ)
    (y.1,Fin.snoc y.2 e.2)

theorem front (p : Path I n) (x : X) (i : I) :
    trip P (n+1) (x,Fin.cons i p) =
      ((trip P n ((P (x,i)).1,p)).1, Fin.snoc (trip P n ((P (x,i)).1,p)).2 (P (x,i)).2) := by
  simp [trip]

theorem exchange (i j : I) (p : Path I n) :
    Fin.snoc (Fin.cons i p) j = (Fin.cons i (Fin.snoc p j) : Path I (n+2)) := by
  funext k
  cases k using Fin.lastCases with
  | last => rw [Fin.snoc_last,show Fin.last (n+1) = (Fin.last n).succ from rfl,
      Fin.cons_succ,Fin.snoc_last]
  | cast l =>
    rw [Fin.snoc_castSucc]
    cases l using Fin.cases with
    | zero => simp
    | succ m => simp

theorem back (p : Path I n) (x : X) (i : I) :
    trip P (n+1) (x,Fin.snoc p i) =
      ((P ((trip P n (x,p)).1,i)).1,
        Fin.cons (P ((trip P n (x,p)).1,i)).2 (trip P n (x,p)).2) := by
  induction n generalizing x with
  | zero =>
    rw [trip,trip,trip]
    simp only [Fin.snoc_zero,Prod.mk.injEq,true_and]
    funext k
    cases k using Fin.cases with
    | zero => simp
    | succ i => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨⟨j,q⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => I)).surjective p
    rw [Fin.consEquiv_apply,exchange,front,front,ih]
    simp only [exchange]


theorem undo (rev : Function.Involutive P) (n : ℕ) :
    Function.Involutive (trip P n) := by
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    rintro ⟨x,p⟩
    obtain ⟨⟨i,q⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => I)).surjective p
    rw [Fin.consEquiv_apply,front,back]
    simp [ih _,rev _]

def reverse (rev : Function.Involutive P) (n : ℕ) : Equiv.Perm (X × Path I n) where
  toFun := trip P n
  invFun := trip P n
  left_inv := undo P rev n
  right_inv := undo P rev n

end FccHP.Power
