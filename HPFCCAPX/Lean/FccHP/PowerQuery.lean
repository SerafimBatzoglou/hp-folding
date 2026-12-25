module

public import FccHP.PowerLower
public import FccHP.TableNetwork

/-! The actual binary constraint queries just the two endpoint reports and checks every eligible position. -/
@[expose] public section
namespace FccHP.Power
open Expander Mix
variable {X I A : Type} {n a b t : ℕ}

variable (P : Equiv.Perm (X × I))

abbrev Rule (X I A : Type) := X × I → A × A → Table.Bit

def baseGraph (C : Rule X I A) : Table.Network X (X × I) A where
  left e := e.1
  right e := (P e).1
  test := C

def violates (C : Rule X I A) (f : X → A) (e : X × I) :=
  decide (¬ (baseGraph P C).holds f e)

def rightWord (w : Full X I t) (a b : Fin t) :=
  (trip P b.val ((P (port P w (stepAt a))).1,after w a b)).2

def check (C : Rule X I A) (w : Full X I t) (r : Report I A t × Report I A t)
    (a b : Fin t) : Table.Bit :=
  C (port P w (stepAt a))
    (r.1 a (piece w 0 a.val (by omega)),r.2 b (rightWord P w a b))

def powered (C : Rule X I A) (t : ℕ) :
    Table.Network X (Sample X I t) (Report I A t) where
  left z := z.1.1
  right z := point P z.1 (z.2.val+1)
  test z r := if ∀ a b, whenAt a b = z.2 → check P C z.1 r a b = 1 then 1 else 0

theorem passes (C : Rule X I A) (R : X → Report I A t) (z : Sample X I t) :
    (powered P C t).holds R z ↔ ∀ a b, whenAt a b = z.2 →
    check P C z.1 (R z.1.1,R (point P z.1 (z.2.val+1))) a b = 1 := by
  simp [Table.Network.holds,powered]

theorem right_stop (w : Full X I t) (a b : Fin t) :
    (trip P b.val ((P (port P w (stepAt a))).1,after w a b)).1 =
    point P w ((whenAt a b).val+1) := by
  rw [← advance P w (stepAt a)]
  change (trip P _ (point P w (a.val+1),piece w (a.val+1) b.val _)).1 = _
  rw [segment,show a.val+1+b.val = (whenAt a b).val+1 by simp [whenAt]; omega]

theorem truthful (rev : Function.Involutive P) (C : Rule X I A) (f : X → A) (ok : ∀ i, (baseGraph P C).holds f i)
    (z : Sample X I t) : (powered P C t).holds (truth P f) z := by
  apply (passes _ _ _ _).mpr
  intro a b h
  rw [← h]
  unfold check truth rightWord
  dsimp only
  rw [← right_stop]
  have g := initial P z.1 (stepAt a)
  simp only [stepAt] at g
  rw [g]
  simp only [Prod.mk.eta,undo P rev b.val _]
  exact ok (port P z.1 (stepAt a))

end FccHP.Power
