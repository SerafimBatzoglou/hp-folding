module

public import HP3D.EvenExclusions

/-! Encode the thirteen EVEN_STREAKS tests of the depth-four comparison. The last request anchors each window. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

def startAt (b : Bool) (f : Test) :=
  if b then previous (previous (previous f)) else previous f
def window (b : Bool) (f : Test) :=
  let two := bothAt f (previous f)
  if b then bothAt two (previous (previous two)) else two

def fromSource : Kind → Test
  | .safe | .head => firstD
  | .free => negated firstD
  | .bypassed | .lifted => previous firstD

def fromTarget : Kind → Test
  | .safe => Release.safePos
  | .head => firstD
  | .free => previous empty
  | .bypassed => previous fresh
  | .lifted => previous firstD

def source (c : Code) := bothAt (window c.1 missed)
  (bothAt (startAt c.1 (fromSource c.2.1))
    (if c.2.2 then after missed else negated (after missed)))

def endTest (b u : Bool) :=
  if u then bothAt Exchange.unitGap (negated (after reserved))
  else negated (bothAt oneNext (bothAt (startAt b (previous missed)) (window b missed)))

def restrictLift (c : Code) (f : Test) :=
  if c.1 = false ∧ c.2.1 = .lifted ∧ c.2.2 = false
  then bothAt f (negated (previous missed)) else f

def dest (c : Code) := restrictLift c (bothAt (window c.1 reserved)
  (bothAt Release.safePos (bothAt (startAt c.1 (fromTarget c.2.1)) (endTest c.1 c.2.2))))

def guard (k : Kind) (z : Scene) :=
  (k = .head → M (low (low z))) ∧ (k = .lifted → sees emptyTwo (low (low (p z))))
def branch (c : Code) (z : Scene) :=
  sees (source c) z ∧ sees (dest c) (low z) ∧ guard c.2.1 (initial c.1 z)

theorem pre : ∀ᶠ z in bulk, ∀ f, sees (previous f) z ↔ sees f (p z) := by
  filter_upwards [previous_test] with z u f
  exact (u f).symm

theorem shift : ∀ᶠ z in bulk, ∀ b f, sees (startAt b f) z ↔ sees f (initial b z) := by
  filter_upwards [pre,before.via pre,before.via (before.via pre)] with z a b c d f
  cases d <;> simp [startAt,initial,a,p,ppp,pp,b,c]

theorem span : ∀ᶠ z in bulk, ∀ b f, sees (window b f) z ↔
    (sees f z ∧ sees f (p z)) ∧ (b = true → sees f (pp z) ∧ sees f (ppp z)) := by
  filter_upwards [pre,before.via pre,before.via (before.via pre)] with z a b c d f
  cases d <;> simp [window,signal_and,p,ppp,pp,a,b,c]

theorem source_info : ∀ᶠ z in bulk, ∀ c, sees (source c) z →
    ((D z ∧ D (p z)) ∧ (c.1 = true → D (pp z) ∧ D (ppp z))) ∧
    sees (fromSource c.2.1) (initial c.1 z) ∧ c.2.2 = decide (D (next z)) := by
  filter_upwards [span,shift,next_test] with z a b d c h
  rw [source,signal_and,signal_and,a,b] at h
  refine ⟨h.1,h.2.1,?_⟩
  have v := h.2.2
  cases u : c.2.2
  · rw [ite_eq_right (by simp [u]),signal_not,← d] at v
    exact (decide_eq_false v).symm
  rw [ite_eq_left u,← d] at v
  exact (decide_eq_true v).symm

end EvenRun
end Scene
end
end HP3D.Profile
