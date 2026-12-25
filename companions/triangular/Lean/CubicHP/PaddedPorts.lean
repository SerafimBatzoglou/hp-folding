module

public import CubicHP.FullPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Extend the occurrence permutation by the identity at padding vertices. -/
@[expose] public section
namespace CubicHP.Normalize

open Amplify Clause Expansion
variable {l m d : ℕ} (F : Formula l m) (f : ∀ k, Port k d → Port k d)

abbrev Socket (d : ℕ) := Fin 3 × Fin d
def sockets (d : ℕ) := (Numbering.fin 3).pair (Numbering.fin d)
variable {n : ℕ} (hn : l ≤ n)

def liftPos (hn : l ≤ n) (z : Occ l × Fin d) : Fin n × Socket d :=
  (z.1.1.castLE hn,z.1.2,z.2)

theorem lift_inj : Function.Injective (liftPos (d := d) hn) := by
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,m⟩,b⟩ h
  simp [liftPos] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

def pad (hn : l ≤ n) (p : Fin n × Socket d) :=
  if h : p.1.val < l then liftPos hn (port F f (⟨p.1.val,h⟩,p.2.1) p.2.2) else p

theorem pad_lift (z : Occ l × Fin d) :
    pad F f hn (liftPos hn z) = liftPos hn (port F f z.1 z.2) := by
  simp [pad,liftPos,z.1.1.isLt]

theorem pad_inj (inj : ∀ k, Function.Injective (f k)) :
    Function.Injective (pad F f hn) := by
  intro x y e
  unfold pad at e
  split at e <;> split at e
  · rename_i hx hy
    have h := port_inj F f inj (a₁ := ((⟨x.1.val,hx⟩,x.2.1),x.2.2))
      (a₂ := ((⟨y.1.val,hy⟩,y.2.1),y.2.2)) (lift_inj hn e)
    simp only [Prod.mk.injEq,Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1.1) (Prod.ext h.1.2 h.2)
  · subst y
    simp [liftPos] at *
  · subst x
    simp [liftPos] at *
  · exact e

end CubicHP.Normalize
