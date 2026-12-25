module

public import HP3D.CompactScanLift

/-! Check each transition by an integer sum of generators, with an explicit successor price. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def coord (a k : ℕ) : ℤ := (((a >>> (5*k)) % 32 : ℕ) : ℤ) - 16

def read (a : ℕ) : Cost := fun k => (coord a k.val : ℝ)
def rays (R : ℕ → ℕ) : Fin 74 → Cost := fun i => read (R i.val)

def total (R : ℕ → ℕ) (k : ℕ) : List ℕ → ℤ
  | [] => 0
  | j::js => coord (R j) k + total R k js

def vector (R : ℕ → ℕ) (js : List ℕ) : Cost := fun k => (total R k.val js : ℝ)

theorem nonneg {R : ℕ → ℕ} {f : LinearCost} (ok : Good (rays R) f)
    {js : List ℕ} (a : js.all (· < 74)) : 0 ≤ f (vector R js) := by
  induction js with
  | nil =>
    rw [show vector R [] = 0 by ext; simp [vector,total],map_zero]
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [show vector R (j::js) = rays R ⟨j,a.1⟩ + vector R js by
      ext; simp [vector,total,rays,read],map_add]
    exact add_nonneg (ok _) (ih a.2)

abbrev Hop := ℕ × List ℕ

def fits (R : ℕ → ℕ) (w x : ℕ) (B : List ℕ) (h : Hop) :=
  B.contains h.1 && h.2.all (· < 74) && (List.range 22).all fun k =>
    decide (coord x k + coord w k = coord h.1 k + total R k h.2)

def route (R : ℕ → ℕ) (w : ℕ) (B : List ℕ) : List ℕ → List Hop → Bool
  | [], _ => true
  | x::xs, h::hs => fits R w x B h && route R w B xs hs
  | _::_, [] => false

theorem one {R : ℕ → ℕ} {f : LinearCost} (ok : Good (rays R) f)
    {A B : List ℕ} {w : ℕ} {hs : List Hop} (d : route R w B A hs) :
    ∀ x ∈ A, ∃ y ∈ B, f (read y) ≤ f (read x)+f (read w) := by
  induction A generalizing hs with
  | nil => simp
  | cons x xs ih =>
    cases hs with
    | nil => simp [route] at d
    | cons h hs =>
      rw [route,Bool.and_eq_true] at d
      obtain ⟨e,t⟩ := d
      simp only [fits,Bool.and_eq_true,List.contains_iff_mem] at e
      intro y v
      rcases List.mem_cons.mp v with rfl|v
      · have c : read y + read w = read h.1 + vector R h.2 := by
          ext k
          have a := of_decide_eq_true (List.all_eq_true.mp e.2 k.val (List.mem_range.mpr k.isLt))
          simp only [Pi.add_apply,read,vector,← Int.cast_add,a]
        have b := congrArg f c
        rw [map_add,map_add] at b
        exact ⟨h.1,e.1.1,by linarith only [b,nonneg ok e.1.2]⟩
      exact ih t y v

structure Edge where
  u : ℕ
  v : ℕ
  w : ℕ

def valid (R : ℕ → ℕ) (V : ℕ → List ℕ) (e : Edge) (hs : List Hop) :=
  !(V e.u).isEmpty && route R e.w (V e.v) (V e.u) hs

theorem passed {R : ℕ → ℕ} {V : ℕ → List ℕ} {f : LinearCost} (ok : Good (rays R) f)
    {e : Edge} {hs : List Hop} (d : valid R V e hs) :
    V e.u ≠ [] ∧ ∀ x ∈ V e.u, ∃ y ∈ V e.v, f (read y) ≤ f (read x)+f (read e.w) := by
  rw [valid,Bool.and_eq_true] at d
  refine ⟨?_,one ok d.2⟩
  intro t
  simp [t] at d

end Scan

end
end HP3D.Profile.Compact
