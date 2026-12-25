module

public import CubicHP.ArmScan
public import CubicHP.ClipCost

/-! Actual schedules at the near meeting, after block selection and
simultaneous collision repairs. Nominal credits still require a
geometric realization. The full 2424 budget leaves 548 for that step. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
open Arm

namespace LocalPlan

def front (w : Word) := Clip.clip (frontTags w) (groups w)
def back (w : Word) := Clip.clip (backTags w) (groups w)

def reward (w : Word) :=
  24*groups w + Shift.earned (8*groups w) (front w) (back w) +
    Shift.earned (8*groups w) (back w) (front w)

variable {w : Word}

theorem safe (k : cutoff ≤ minority w) :
    Clip.Safe (frontTags w) (groups w) ∧ Clip.Safe (backTags w) (groups w) :=
  ⟨⟨(front_yield w).ready,(clip_budget k).left⟩,
   ⟨(back_yield w).ready,(clip_budget k).right⟩⟩

theorem clipped (k : cutoff ≤ minority w) :
    Clipped (8*groups w) (front w) ∧ Clipped (8*groups w) (back w) :=
  ⟨(safe k).1.clipped,(safe k).2.clipped⟩

theorem earned (k : cutoff ≤ minority w) :
    3*(minority w + Circle.height w ((plans w).cut w)) + (plans w).payment w ≤
      2*(reward w + 1876) := by
  have u := clip_budget k
  have d : (frontTags w).length + (backTags w).length ≤ 16*groups w+144 := u.deficit
  have f := u.discarded _ _ (Clip.dummy_le (frontTags w)) (Clip.dummy_le (backTags w))
  have a := Clip.together (safe k).1 (safe k).2 f
  rw [exact_credits]
  unfold reward front back
  omega

end LocalPlan

/-- Realize the computed tags by a polynomial-time fold. The error
allowance includes the end and turn costs. -/
def MixedWalk : Prop :=
  ∃ m : Solver, Cost.Program m ∧ ∀ w, cutoff ≤ minority w →
    LocalPlan.reward w ≤ (m w).score + 548

def CircularWalk : Prop :=
  ∃ c : Solver, Cost.Program c ∧ ∀ w, cutoff ≤ minority w →
    ∃ b, Bands.Circular (minority w) (c w).score ((LocalPlan.plans w).price w) b

theorem walks_suffice (mixed : MixedWalk) (circular : CircularWalk) : Target := by
  obtain ⟨m,mp,h⟩ := mixed
  obtain ⟨c,cp,g⟩ := circular
  apply physical_suffices
  intro _ _
  refine ⟨m,c,mp,cp,?_⟩
  intro w k
  have add {x y : ℕ} (a : x ≤ y+548) : 2*(x+1876) ≤ 2*(y+2424) := by omega
  exact ⟨(LocalPlan.earned k).trans (add (h w k)),g w k⟩

end
end CubicHP.Ratio
