module

public import HP3D.LongFrame

/-! All five placements of a six-line tube. A double return visits a selected pair before entering the tube. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

inductive Style where
  | down | center | up | double (f : Bool)
  deriving DecidableEq

namespace Style
def route : Style → Route
  | .down => .down
  | .center => .center
  | .up => .up
  | .double false => .nested
  | .double true => .deep

def plus : Style → Bool
  | .up => true
  | .double f => f
  | _ => false

def high : Style → ℤ
  | .center => 3
  | .double f => Face.rise f
  | _ => 2

def dock (c : Style) (x : ℤ) := pt x c.high (if c = .center then -1 else 0)

def port : Style → ℤ → Cell
  | .double f => fun x => Face.head x f
  | c => c.dock

def y : Style → ℤ
  | .double false | .center => 3
  | _ => 2

def z : Style → ℤ
  | .down => 0
  | .center => 1
  | .up => 2
  | .double false => -2
  | .double true => 4

def rail : Style → Bool
  | .down | .double false => true
  | _ => false

def bay (c : Style) := frame (c.port 0) (c.port 1) (tunnel c.y c.z)

theorem lip (c : Style) (x : ℤ) : Step (c.port x) (entry x c.y c.z c.rail) := by
  match c with
  | .down | .center | .up | .double true | .double false =>
    simp [port,dock,high,Face.head,Face.sign,entry,y,z,rail,railZ,step_delta]
    decide

theorem outside (c : Style) (x : ℤ) : c.port x ∉ tunnel c.y c.z := by
  match c with
  | .down | .center | .up | .double true | .double false =>
    simp [port,dock,high,Face.head,Face.sign,tunnel,y,z]

@[simp] theorem port_x (c : Style) (x : ℤ) : c.port x 0 = x := by
  cases c <;> rfl

theorem core_path {τ : ℕ → Prop} {n k : ℕ} {r : ℕ → ℕ} (c : Style)
    (h : Roster τ n k r) (e : 2 ≤ k) :
    Painted (Within τ n) c.bay (c.port 0) (c.port 1) n
      (14+10*((k-3)/2)) ((k-3)/2) := by
  have p := enter (install h e c.y c.z c.rail) (by have := h.space e; omega)
    (c.lip 0) (c.lip 1).symm (fun u => by
      have := congrFun u 0
      simp at this) (c.outside 0) (c.outside 1)
  exact p.mono (Set.Subset.refl _) (by omega) le_rfl (fun _ _ => id)

end Style

end Long

end HP3D.Profile.Runs.Returns
