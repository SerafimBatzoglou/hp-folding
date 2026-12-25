module

public import HP3D.EvenSound

/-! Only the head and lifted cases have a guard. The precise displacement on the third row disappears on taking the mean. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace EvenRun
open Run Terminal Trade

def rate (c : Code) (r : Rates) (i : Bool) :=
  if c.2.1 = .head then tripleCost (source c) (dest c) reserved r i
  else if c.2.1 = .lifted then tripleCost (source c) (dest c) emptyTwo r i
  else pairCost (source c) (dest c) r i

def totalRate (r : Rates) (i : Bool) := ∑ c ∈ codes, rate c r i

theorem opening_at (b : Bool) : ∀ᶠ z in bulk,
    initial b z = (same 0 (if b then -3 else -1)).go z := by
  filter_upwards [before.combine before,(before.join before).combine before] with z a d
  cases b
  · rfl
  change before.go (before.go (before.go z)) = _
  rw [a,d]; rfl

theorem guards_at (b : Bool) : ∀ᶠ z in bulk,
    low (low (initial b z)) = (same 2 (if b then -3 else -1)).go z ∧
    low (low (p (initial b z))) = (same 2 (if b then -4 else -2)).go z := by
  let m := same 0 (if b then -3 else -1)
  filter_upwards [opening_at b,m.combine below,(m.join below).combine below,
    m.combine before,(m.join before).combine below,((m.join before).join below).combine below]
    with z a d e q g u
  change initial b z = m.go z at a
  unfold low p
  rw [a,d,e,q,g,u]
  cases b <;> exact ⟨rfl,rfl⟩

variable (L : Limit)
theorem branch_rate (c : Code) : prob L (branch c) = Sample.neutral (rate c L.rate) := by
  by_cases d : c.2.1 = .head
  · have w : rate c L.rate = tripleCost (source c) (dest c) reserved L.rate := by
      funext i; simp [rate,d]
    rw [w,← triple_prob L 0 (if c.1 then -3 else -1)]
    apply prob_iff
    filter_upwards [guards_at c.1] with z e
    simp only [branch,guard,e.1,d]
    simp [triple,M,same,low,below]
  by_cases v : c.2.1 = .lifted
  · have w : rate c L.rate = tripleCost (source c) (dest c) emptyTwo L.rate := by
      funext i; simp [rate,v]
    rw [w,← triple_prob L 0 (if c.1 then -4 else -2)]
    apply prob_iff
    filter_upwards [guards_at c.1] with z e
    simp only [branch,guard,e.2,v]
    simp [triple,same,low,below]
  have w : rate c L.rate = pairCost (source c) (dest c) L.rate := by
    funext i; simp [rate,d,v]
  rw [w,← pair_prob L 0]
  apply prob_iff
  filter_upwards with z
  simp [branch,guard,low,d,v,meet,below,same]

def event := family codes branch

theorem event_rate : prob L event = Sample.neutral (totalRate L.rate) := by
  rw [event,family_prob L codes branch key (by
    filter_upwards [fits_key,sound] with z a b c e h
    exact a _ (b _ e h)),show Sample.neutral (totalRate L.rate) = _ from
      product_sum codes (fun c => rate c L.rate)]
  exact sum_congr rfl (fun c _ => branch_rate L c)

end EvenRun
end Scene
end
end HP3D.Profile
