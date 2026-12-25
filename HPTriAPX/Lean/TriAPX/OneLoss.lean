module
public import TriAPX.OneClock

/-! Transfer a fixed source gap to the one-level scheduled host.
The negative direction uses no drawing or promised score. -/
@[expose] public section
namespace TriAPX.Patch.Single
open Dimensions
variable {A : Single} {J : A.P.anchors.Insert} {U : J.Disks A.C} {cut : ℕ}
    {d g : ℕ}

structure Clock (A : Single) {J : A.P.anchors.Insert} (U : J.Disks A.C) (cut : ℕ) : Prop where
  floor : A.P.EndTimes J cut
  early : ∀ x, U.first x+(A.C.text x).s ≤ cut
  gates : A.GateTimes U
  rows : A.RowTimes U

namespace Clock
variable (h : A.Clock U cut)

def data := A.P.book U h.floor h.early
def table (A : Single) {J : A.P.anchors.Insert} (U : J.Disks A.C) :=
  varTable U A.gate A.variableIndex

def layout (bound : A.F.Bounded d) : h.data.plan.Layout (table A U) A.F A.period d :=
  (A.timing U h.rows).layout h.data (A.supply U h.gates) bound

def decode (f : Fold U.valid.host.word) :=
  h.data.plan.decode (table A U) f

theorem sound (bound : A.F.Bounded d) (f : Fold U.valid.host.word) :
    (failures A.F (h.decode f)).card*A.period ≤
      (82*(ceiling U.valid.host.word-f.score)*A.period+968*A.n)*d :=
  (A.P.inventory U A.count).sound (h.layout bound) f

include h in
theorem below (bound : A.F.Bounded d) (fraction : 1 ≤ g) (period : 1936*d*g ≤ A.period)
    (far : A.F.Far g) : Below U.valid.host.word (gapFactor d g A.D.bound) :=
  (A.P.inventory U A.count).below (h.layout bound) fraction period far

include h in
theorem reject (bound : A.F.Bounded d) (fraction : 1 ≤ g) (period : 1936*d*g ≤ A.period)
    (far : A.F.Far g) (f : Fold U.valid.host.word) :
    ¬highScore f (gapFactor d g A.D.bound) :=
  (h.below bound fraction period far).reject f

end Clock
end TriAPX.Patch.Single
