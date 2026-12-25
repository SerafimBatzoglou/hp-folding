module

public import HP3D.StripFrontier

/-! Only the credit entries actually used by a continuation need to be transferred at each step. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train
open Detour.Library.Dense

/-- An entry requires a particular credit, next row, and suffix set aside before it. -/
abbrev Request := Flags → ℕ → ℤ → Prop

def AtCut (M Z : ℕ) (a : Credit) (u : Flags) (z : ℤ) (F : Request) :=
  ∀ w i r, F w i r → Hold M Z a u w i (z+r)

def start (a : Credit) : Request := fun w i r => w=[] ∧ a i r

/-- The extra flag may finish a sequence of rows, remain pending, or
extend the preceding bridge when a row has already been funded. -/
inductive Rule (M Z : ℕ) (F : Request) (x : Bool) (cost : ℤ)
    (past : Bool) : Flags → ℕ → ℤ → Prop where
  | wait {w i r s} (e : F w i r) (h : cost+s ≤ r) : Rule M Z F x cost past (w++[x]) i s
  | spend {w i j v r s} (e : F w i r) (t : Stock M Z i j (w++[x]) v)
      (h : cost+s ≤ r + 200*(v:ℤ)) : Rule M Z F x cost past [] j s
  | extend {i r s} (e : F [] i r) (b : past = true) (h : cost+s ≤ r) :
      Rule M Z F x cost past [] i s

def Progresses (M Z : ℕ) (F G : Request) (x : Bool) (cost : ℤ) (past : Bool) :=
  ∀ w i r, G w i r → Rule M Z F x cost past w i r

variable {M Z : ℕ} {a b : Credit} {u : Flags} {z cost : ℤ} {F G : Request} {x past : Bool}

theorem beginCut (M Z : ℕ) (a : Credit) : AtCut M Z a [] 0 (start a) := by
  rintro w i r ⟨rfl,h⟩
  exact ⟨[],rfl,.inl ⟨rfl,r,h,by omega⟩⟩

theorem AtCut.step (h : AtCut M Z a u z F) (e : Progresses M Z F G x cost past)
    (l : u.length ≤ Z) (t : past = true → u ≠ []) :
    AtCut M Z a (u++[x]) (z+cost) G := by
  intro w i s p
  cases e w i s p with
  | wait g _ => exact (h _ _ _ g).wait (by omega)
  | spend g j _ => exact (h _ _ _ g).spend j (by omega)
  | extend g v _ => exact (h _ _ _ g).prolong (t v) l (by omega)

theorem AtCut.fund (h : AtCut M Z a u z F) (e : u ≠ [])
    (g : ∀ i r, b i r → F [] i r) : Fund M Z a b u z := by
  intro j r v
  obtain ⟨w,t,p⟩ := h [] j r (g _ _ v)
  rw [List.append_nil] at t
  subst w
  exact p.resolve_left fun a => e a.1

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
