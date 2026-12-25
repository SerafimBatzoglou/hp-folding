module
public import TriAPX.InsertTrace

/-! Translate the local insert to the rectangle in the third hexagon,
attach the exterior sweep and read in final backbone order. -/
@[expose] public section
namespace TriAPX.Patch

namespace Dimensions
variable (P : Dimensions)

def midpoint : Site := (P.R/2,P.R)
def pocket := Three.sweep P.window

theorem translatedBox {z : Site}
    (p : -P.west < z.1 ∧ z.1 ≤ P.east ∧ -P.H < z.2 ∧ z.2 ≤ -1) :
    P.pocket.box (z+P.midpoint) := by
  change P.R/2-P.west ≤ z.1+P.R/2 ∧ z.1+P.R/2 ≤ P.R/2+P.east ∧
    P.R-1-P.H < z.2+P.R ∧ z.2+P.R ≤ P.R-1
  omega

theorem roofPoint (x : ℤ) :
    ((x,-1) : Site)+P.midpoint = (P.R/2+x,P.R-1) := by
  simp only [midpoint,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  constructor <;> ring

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v)

def pocketInsert : A.P.pocket.Insert where
  path := (A.insertPath a).shift A.P.midpoint
  x := A.P.R/2+c 0 A.P.k
  start := (congrArg (· + A.P.midpoint) (A.insertEnds a).1).trans (A.P.roofPoint _)
  finish := (congrArg (· + A.P.midpoint) (A.insertEnds a).2).trans (A.P.roofPoint _)
  contained z m := by
    obtain ⟨i,l,r,rfl⟩ := m
    have u := A.insertSites a ⟨i,l,r,rfl⟩
    exact A.P.translatedBox ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩

def sweptPath := (A.pocketInsert a).reading
def sweepStart : ℤ := (A.rail.J.M.finish 1 false : ℤ)+A.P.K

theorem sweptEnds :
    (A.sweptPath a).start = (-c 1 A.P.k,-(A.P.R-1)) ∧
    (A.sweptPath a).finish = (A.P.R/2+c 0 A.P.k,A.P.R-1) :=
  (A.pocketInsert a).ends

theorem sweptInside {z : Site} (m : (A.sweptPath a).visits z) : gauge z ≤ A.P.R-1 :=
  (A.pocketInsert a).bounded m

theorem sweptLen :
    (A.sweptPath a).len = A.P.pocket.path.len+1+(A.rail.J.data.s : ℤ) := by
  change (A.insertPath a).len+1+A.P.pocket.path.len = _
  rw [A.insertSize]
  ring

private theorem transferOffset {k : ℕ} {S : Slots.GuardScale k} (T : Timing S)
    (M : Schedule k) (W : S.Window) (Q : Pocket) (d t : ℤ)
    (clock : T.clock = M) (window : T.W = W) (sweep : Three.sweep W = Q)
    (shift : S.K = d) (start : (M.finish 1 false : ℤ)+d = t) :
    (T.offset : ℤ) = t + Q.path.len + 1 := by
  rw [T.offset_eq,clock,window,sweep,shift,start]

theorem sweepOffset : (A.rail.J.T.offset : ℤ) = A.sweepStart+A.P.pocket.path.len+1 :=
  transferOffset A.rail.J.T A.rail.J.M A.P.window A.P.pocket A.P.K A.sweepStart
    rfl rfl rfl rfl rfl

theorem sweepEnd :
    A.sweepStart+(A.sweptPath a).len+A.P.K = A.rail.J.M.ar := by
  have u : (A.rail.J.M.ar : ℤ) = (A.rail.J.T.offset : ℤ)+A.rail.J.data.s+A.P.K :=
    A.rail.J.T.remaining
  rw [A.sweptLen,u,A.sweepOffset]
  ring

end Single
end TriAPX.Patch
