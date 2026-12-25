module

public import SquareFold.JointPrice
public import SquareFold.Small

/-! The insertion candidate may be compared to independent proposals
for every request. A proof of the directed estimate is needed only
when the center product leaves a positive deficit. -/
@[expose] public section
namespace SquareFold
open SquareHP SquareFold.Units

abbrev Candidate := (w : Word) → ℕ → Fold w

def Seeded (base : Candidate) := ∀ w c, jointAt c (base w c)

theorem seeded_exists : ∃ base : Candidate, Seeded base :=
  ⟨fun w c => Classical.choose (joint_witness w c),
    fun w c => Classical.choose_spec (joint_witness w c)⟩

def combine (base other : Candidate) (w : Word) (c : ℕ) :=
  selectFold c (base w c) (other w c)

def combinedPlans (interval : (w : Word) → Fold w) (base other : Candidate) :=
  makePlans interval (combine base other) (fun w => combine base other w (cap w))

namespace Plans

def Difficult (p : Plans) : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    HardCenter r.1 r.2 (score c f) → directedCost r.1 r.2 (score c f) ≤ 4*allowance r.1 r.2

variable {base other : Candidate} {interval : (w : Word) → Fold w}

theorem Request.joint {w : Word} {c : ℕ} {f : Fold w} {e : Bool}
    (h : (combinedPlans interval base other).Request c f e) (g : Seeded base) : jointAt c f := by
  cases h with
  | mid i _ w _ _ => exact (g w _).more (other w (entry i).1)
  | large w _ => exact (g w _).more (other w (cap w))

theorem combined_insertions (g : Seeded base) :
    (combinedPlans interval base other).InsertionRules :=
  fun h => (h.joint g).ordinary

theorem combined_centers (g : Seeded base)
    (h : (combinedPlans interval base other).Difficult) :
    (combinedPlans interval base other).CenterRule := by
  intro w c f e r
  exact Joint.center (r.joint g) (arms_disjoint w c) (chosen r.fit.2).1 (h r)

theorem combined_finer (g : (makePlans interval other (fun w => other w (cap w))).Finer) :
    (combinedPlans interval base other).Finer := by
  intro i u w h a
  have l : (entry i).2 ≤ paid (other w (entry i).1) (selected w (entry i).1) := g i u w h a
  change _ ≤ paid (selectFold (entry i).1 (base w (entry i).1) (other w (entry i).1)) _
  rw [select_paid]
  exact le_max_of_le_right l

end Plans
end SquareFold
