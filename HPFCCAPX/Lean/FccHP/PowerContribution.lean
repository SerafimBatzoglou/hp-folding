module

public import FccHP.PowerPopularity
public import FccHP.MixEstimate

/-! A counted position requires a marked middle edge and two votes for its decoded endpoints. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I)) (R : X → Report I A t)

abbrev Full (X I : Type) (t : ℕ) := Walk X I (2*t)
abbrev Length (t : ℕ) := Fin (2*t-1)
abbrev Sample (X I : Type) (t : ℕ) := Full X I t × Length t

def whenAt (a b : Fin t) : Length t := ⟨a.val+b.val,by omega⟩
def stepAt (a : Fin t) : Fin (2*t) := ⟨a.val,by omega⟩

def after (w : Full X I t) (a b : Fin t) :=
  piece w (a.val+1) b.val (by omega)

variable [DecidableEq A] (f : X → A) (u : X × I → Bool)

def weight (a b : Fin t) (e : X × I) (p : Path I a.val) (q : Path I b.val) :=
  mark u e * agrees P R f e.1 a p * agrees P R f (P e).1 b q

def contribution (w : Full X I t) (a b : Fin t) :=
  weight P R f u a b (port P w (stepAt a)) (outward P w a.val (by omega)).2 (after w a b)

def score (z : Sample X I t) :=
  ∑ a : Fin t, ∑ b : Fin t, if whenAt a b = z.2 then contribution P R f u z.1 a b else 0

theorem weight_bounds (a b : Fin t) (e : X × I) (p : Path I a.val) (q : Path I b.val) :
    0 ≤ weight P R f u a b e p q ∧ weight P R f u a b e p q ≤ mark u e := by
  unfold weight mark agrees
  split_ifs <;> norm_num

theorem value (w : Full X I t) (a b : Fin t) :
    0 ≤ contribution P R f u w a b ∧
    contribution P R f u w a b ≤ mark u (port P w (stepAt a)) :=
  weight_bounds _ _ _ _ _ _ _ _ _

end FccHP.Power
