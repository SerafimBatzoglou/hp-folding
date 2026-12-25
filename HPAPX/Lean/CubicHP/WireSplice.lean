module

public import CubicHP.CheckTransfer

/-! Compose circuits by preserving wire addresses through the first computation. -/
@[expose] public section
namespace CubicHP.Wires

open Clause Amplify

def splice {n : ℕ} (c : Circuit n) (k : Expr.Cont n) : Circuit n :=
  match c with
  | .out i => k id i
  | .gate g r => .gate g (splice r (fun α u => k (α ∘ Fin.succ) u))

theorem splice_spec {n : ℕ} (c : Circuit n) (k : Expr.Cont n) (z : Assignment n)
    (out : Bool) (count : ℕ)
    (h : ∀ {m} (α : Fin n → Fin m) (i : Fin m) (y : Assignment m),
      y ∘ α = z → decide (y i = 1) = c.run z →
      (k α i).run y = out ∧ (k α i).gates = count) :
    (splice c k).run z = out ∧ (splice c k).gates = count + c.gates := by
  induction c with
  | out i => exact h id _ z rfl rfl
  | gate g r ih =>
    rw [splice,Circuit.run,Circuit.gates,Circuit.gates]
    have a := ih (fun α u => k (α ∘ Fin.succ) u) (Fin.cons (g.eval z) z) (by
      intro m α i y eq b
      apply h _ _ _ _ b
      rw [← Function.comp_assoc,eq]
      funext j
      simp)
    exact ⟨a.1,congrArg Nat.succ a.2⟩

namespace Device
variable {X Y : Type}

def join (op : Bool → Bool → Bool) (a b : Device X) : Device X where
  build ρ := splice (a.build ρ) fun α u =>
    splice (b.build (α ∘ ρ)) fun β v =>
      .gate ⟨β u,v,fun i j => flag (op (decide (i=1)) (decide (j=1)))⟩ (.out 0)
  run z := op (a.run z) (b.run z)
  cost := 1+b.cost+a.cost
  spec ρ z := by
    rw [← (a.spec ρ z).2]
    apply splice_spec
    intro m α u y rel hu
    rw [(a.spec ρ z).1] at hu
    rw [← (b.spec (α ∘ ρ) y).2]
    apply splice_spec
    intro l β v t rel' hv
    rw [(b.spec _ _).1,← Function.comp_assoc,rel] at hv
    have eq : decide (t (β u) = 1) = a.run (z ∘ ρ) := by rw [show t (β u) = y u from congrFun rel' u,hu]
    constructor
    · simp only [Circuit.run,Gate.eval,Fin.cons_zero,eq,hv]
      simp [flag]
    · rfl

def pull (p : Device Y) (f : Y → X) : Device X where
  build ρ := p.build (ρ ∘ f)
  run z := p.run (z ∘ f)
  cost := p.cost
  spec ρ z := p.spec (ρ ∘ f) z

end Device

namespace Device
variable {X I : Type}

/-- Return the first enabled entry or the supplied fallback. -/
def choose (test val : I → Device X) (fallback : Device X) : List I → Device X
  | [] => fallback
  | i :: l =>
    join (· || ·) (join (· && ·) (test i) (val i))
      (join (fun a b => (!a) && b) (test i) (choose test val fallback l))

theorem choose_eval (test val : I → Device X) (fallback : Device X) (l : List I) (z : X → Bit) :
    (choose test val fallback l).run z =
      (((l.find? fun i => (test i).run z).map val).getD fallback).run z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : (test i).run z <;> simp [choose,join,e,ih]

theorem choose_cost (test val : I → Device X) (fallback : Device X) (l : List I)
    {b : ℕ} (zero : ∀ i, (test i).cost = 0) (small : ∀ i, (val i).cost ≤ b) :
    (choose test val fallback l).cost ≤ fallback.cost + l.length * (b+3) := by
  induction l with
  | nil => simp [choose]
  | cons a l ih =>
    simp only [choose,join,zero,List.length_cons,Nat.succ_mul]
    have h := small a
    omega

end Device

end CubicHP.Wires
