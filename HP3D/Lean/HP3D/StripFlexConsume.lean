module

public import HP3D.StripFlexDirectory

/-! A credited compressed interior, a possibly lengthened exit, and the exact payment after consuming both. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

open Library.Dense

variable {s : Burst.Shape} {f g u : Flags} {x : Bool} {D : ℤ} {v : ℕ}

theorem consume (a : s.checked) (b : s.base ≤ 384)
    (e : u++[x]=f++g) (h : available s.i f v) (l : f.length≤27)
    (n : g≠[]) (m : g.length≤28) (p : x=true → g≠[false])
    (w : v≤4*f.length)
    (c : D + f.length + g.length ≤ (s.n:ℤ) + 1 + v + plainCost g) :
    Move s.i s.i u x D := by
  simp only [Burst.Shape.checked,decide_eq_true_eq] at a
  have t : plainCost g ≤ g.length := by unfold plainCost;split <;> omega
  have z := congrArg List.length e
  simp only [List.length_append,List.length_singleton] at z
  refine ⟨s.i,v,f,g,sameEntrance a.1,sameExit _,e,h,l,n,m,p,by omega,?_⟩
  unfold prepaid
  omega

theorem inside (a : s.checked) (b : s.base ≤ 384) (h : available s.i f v)
    (l : f.length≤27) (w : v≤4*f.length) (x : Bool)
    (c : D + f.length ≤ (s.n:ℤ) + v) : Move s.i s.i f x D := by
  apply consume a b rfl h l (by simp) (by simp) (fun y => by simp [y]) w
  simp only [List.length_singleton]
  omega

theorem lastPair (a : s.checked) (b : s.base ≤ 384) (h : s.fits f) (y x : Bool) :
    Move s.i s.i (f++[y]) x ((plainCost [y,x]:ℤ)-1) := by
  obtain ⟨l,m,r⟩ := Burst.Shape.valid a h
  refine consume (f:=f) (g:=[y,x]) a b (by simp) r m (by simp) (by simp)
    (by simp) (by omega) ?_
  simp only [Burst.Shape.checked,decide_eq_true_eq] at a
  simp only [List.length_cons,List.length_nil]
  omega

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
