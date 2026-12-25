module

public import FccHP.RotationDirection

/-! For both directions, compute the actual padded family used in the global mixer by a total polynomial-time machine. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def run (forward : Bool) (H : Seed q) (a : Data) :=
  answer forward (q^8*q^4) (q^4) (a,generate H a)

def orient (forward : Bool) (G : Map n D) := if forward then G else G.symm

theorem fast (h : 1 < q^8) (H : Seed q) (forward : Bool) : Fast (run forward H) := by
  have z : 0 < q := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at h
  obtain ⟨p⟩ := producer h H
  obtain ⟨r⟩ := Keep.retain p
  obtain ⟨a⟩ := runner forward (by positivity : 0 < q^8*q^4) (by positivity : 0 < q^4)
  exact ⟨r.comp a⟩

theorem routes (h : 1 < q^8) (H : Seed q) (forward : Bool) :
    Port.Routes (fun n => orient forward (Expander.allSizes h (Expander.tower H) n))
      (run forward H) := by
  intro n x d
  obtain ⟨a,b,e⟩ := Port.unpack n x.val d.val
  simp only [run,answer,generate,target,a,b,e]
  have u : directed forward (q^8*q^4) (q^4)
      (table n (Expander.tower H (Nat.clog (q^8) n))) x.val d.val =
      nat (orient forward (Expander.allSizes h (Expander.tower H) n) (x,d)) := by
    cases forward
    · exact reverse_eq h H (x,d)
    exact query_eq h H (x,d)
  rw [a,u]
  rfl

local instance : Fact (Nat.Prime 449) := ⟨Expander.prime449⟩

def global (forward : Bool) := run forward (Expander.seed 449)

theorem certified (forward : Bool) :
    Fast (global forward) ∧
    Port.Routes (fun n => orient forward (Mix.global n)) (global forward) :=
  ⟨fast (by decide : 1 < 449^8) (Expander.seed 449) forward,
    routes (by decide : 1 < 449^8) (Expander.seed 449) forward⟩

end FccHP.Rotation
