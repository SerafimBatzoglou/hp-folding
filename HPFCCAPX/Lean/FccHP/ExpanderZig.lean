module

public import FccHP.ExpanderWalk

/-! Explicit rotation maps for squared walks and the zig-zag product.
Each step preserves the returned port so all maps are permutations. -/
@[expose] public section
namespace FccHP.Expander
open scoped BigOperators
variable {X I J Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype Y]

def shift (G : Equiv.Perm (X × I)) : Equiv.Perm (X × (I × I)) where
  toFun p := let z := G (p.1,p.2.1); (z.1,p.2.2,z.2)
  invFun p := let z := G.symm (p.1,p.2.2); (z.1,z.2,p.2.1)
  left_inv p := by simp
  right_inv p := by simp

def square (G : Equiv.Perm (X × I)) := (shift G).trans (shift G)

omit [Fintype X] in
theorem square_walk (G : Equiv.Perm (X × I)) (f : X → ℚ) :
    walk (square G) f = walk G (walk G f) := by
  funext x
  exact avg_prod (fun p => f (square G (x,p)).1)

theorem square_contracts [Nonempty I] {G : Equiv.Perm (X × I)} (h : Contracts G (1/4)) :
    Contracts (square G) (1/16) := by
  intro f z
  rw [square_walk]
  linarith only [h f z,h (walk G f) ((walk_mean _ _).trans z)]

def step (X : Type) (H : Equiv.Perm (I × J)) : Equiv.Perm ((X × I) × (J × J)) :=
  let e := Equiv.prodAssoc X I (J × J)
  (e.trans ((Equiv.refl X).prodCongr (shift H))).trans e.symm

def zig (G : Equiv.Perm (X × I)) (H : Equiv.Perm (I × J)) :=
  ((step X H).trans (G.prodCongr (Equiv.refl _))).trans (step X H)

def layer (H : Equiv.Perm (I × J)) (f : X × I → ℚ) (e : X × I) :=
  walk H (fun i => f (e.1,i)) e.2

omit [Fintype X] [Fintype I] in
theorem zig_walk (G : Equiv.Perm (X × I)) (H : Equiv.Perm (I × J)) (f : X × I → ℚ) :
    walk (zig G H) f = layer H (fun e => layer H f (G e)) := by
  funext x
  exact avg_prod (fun p => f (zig G H (x,p)).1)

end FccHP.Expander
