module

public import HP3D.StripBurstFinish

/-! Local charges for the strip estimates left after BURST, including both possible fifth flags. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

inductive Plan where
  | steep | plain | five | six | seven | nineteen | twenty
  deriving DecidableEq

namespace Plan

def cost : Plan → Flags → ℤ
  | .steep => localSteep
  | .plain => localPlain
  | .five => (Affine.invoice 5).localCost
  | .six => (Affine.invoice 6).localCost
  | .seven => (Affine.invoice 7).localCost
  | .nineteen => (Affine.invoice 19).localCost
  | .twenty => (Affine.invoice 20).localCost

def shift : Plan → ℤ
  | .steep | .plain => 0
  | .five => -300
  | .six => -112
  | .seven => -240
  | .nineteen => -238
  | .twenty => -958

def price (q : Plan) (x y z a b : Bool) : ℤ :=
  let f := Burst.marker x
  let r := Burst.marker (x && !y)
  let t := Burst.marker (x && y && z)
  let w := Burst.marker (x && y && z && a)
  match q with
  | .steep => 744-338*f-145*r
  | .plain => 720-275*f-112*r
  | .five => 720-275*f-300*r+300*(t-w)
  | .six => 714-272*f-112*r+10*t+75*Burst.marker (x && y && !z && a && b)
  | .seven => 720-285*f-240*r-45*t+85*w
  | .nineteen => 720-245*f-238*r-167*Burst.marker (x && y && z && a && !b)
  | .twenty => 720+168*f-958*r-387*t-56*w

theorem identity (q : Plan) (x y z a b : Bool) :
    q.cost [x,y,z,a,b] =
      q.price x y z a b + 200 + q.shift*(Burst.marker y-Burst.marker x) := by
  cases q <;> revert x y z a b <;> decide +kernel

theorem bounded (q : Plan) (x y z a b : Bool) :
    -1200 ≤ q.price x y z a b ∧ q.price x y z a b ≤ 900 := by
  cases q <;> revert x y z a b <;> decide +kernel

theorem offset (q : Plan) : -1000 ≤ q.shift ∧ q.shift ≤ 0 := by
  cases q <;> decide +kernel

end Plan

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
