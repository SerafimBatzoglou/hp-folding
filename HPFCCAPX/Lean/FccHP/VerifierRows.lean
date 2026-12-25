module

public import FccHP.VerifierAccumulator

/-! All transitions are four-bit checks with an explicit address for each field residue. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

variable {p : ℕ} [Fact p.Prime]

abbrev Cell (t p : ℕ) := Fin p × Fin (t+1) × ZMod p
abbrev Start (p : ℕ) := Fin p × ZMod p
abbrev Step (t p : ℕ) := Fin p × Fin t × ZMod p

def table (p : ℕ) [Fact p.Prime] (w : Bits t) (s : Cell t p) : Bool :=
  live w s.1 s.2.1.val s.2.2

def initial (cell : Cell t p → V) (s : Start p) : Rule V :=
  Rule.one (cell (s.1,0,s.2)) (fun b => decide (b = decide ((0:ZMod p) = s.2)))

def advance (input : Fin t → V) (cell : Cell t p → V) (s : Step t p) : Rule V :=
  let (x,i,z) := s
  Rule.four (input i) (cell (x,i.castSucc,z-increment x i))
    (cell (x,i.castSucc,z)) (cell (x,i.succ,z))
    (fun b y n r => decide (r = if b then y else n))

variable (input : Fin t → V) (cell : Cell t p → V) (f : V → Bool)

theorem start_iff (x : Fin p) (z : ZMod p) :
    (initial cell (x,z)).Holds f ↔
      f (cell (x,0,z)) = decide ((0:ZMod p) = z) :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem step_iff (x : Fin p) (i : Fin t) (z : ZMod p) :
    (advance input cell (x,i,z)).Holds f ↔
      f (cell (x,i.succ,z)) = if f (input i) then f (cell (x,i.castSucc,z-increment x i))
        else f (cell (x,i.castSucc,z)) :=
  ⟨of_decide_eq_true,decide_eq_true⟩

theorem rows_iff :
    ((∀ s, (initial cell s).Holds f) ∧ (∀ s, (advance input cell s).Holds f)) ↔
    f ∘ cell = table p (f ∘ input) := by
  constructor
  · rintro ⟨h,g⟩
    funext ⟨x,k,z⟩
    change f (cell (x,k,z)) = live (f ∘ input) x k.val z
    induction k using Fin.induction generalizing z with
    | zero =>
      rw [live,Fin.val_zero,begin_zero]
      exact (start_iff cell f _ _).mp (h _)
    | succ i ih =>
      rw [(step_iff input cell f x i z).mp (g _),ih,ih,Fin.val_succ,live_step]
      rfl
  intro e
  have q (x : Fin p) (k : Fin (t+1)) (z : ZMod p) :
      f (cell (x,k,z)) = live (f ∘ input) x k.val z := congrFun e (x,k,z)
  constructor
  · rintro ⟨x,z⟩
    rw [start_iff,q,live,Fin.val_zero,begin_zero]
  rintro ⟨x,i,z⟩
  rw [step_iff,q,q,q,Fin.val_succ,live_step]
  rfl
end FccHP.Verifier
