module
public import Ratio.Graph
public import Ratio.Conclusion

/-! Soundness of certificate A, with no truncation in any hypothesis. -/
@[expose] public section
namespace Ratio

variable {ι α : Type} {G : Graph ι}

/-- Missing coordinates are represented by none. -/
structure Profiles (G : Graph ι) (α : Type) where
  base : α
  extend : Flag → α → α
  positive : α → Bool
  value : α → ι → Option ℤ
  emptyTag : positive base = true
  stepTag : ∀ k x, positive (extend k x) = tag [k]
  empty : ∀ i z, value base i = some z → G.last i ∧ z ≤ 0

namespace Profiles

variable (P : Profiles G α)

def node : Flags → α
  | [] => P.base
  | k::t => P.extend k (node t)

theorem node_tag (w : Flags) : P.positive (P.node w) = tag w := by
  cases w with
  | nil => exact P.emptyTag
  | cons k t =>
    rw [node,P.stepTag]
    cases k <;> rfl

def Transfer (m : ℕ) (priceOf : Flag → α → ℤ) : Prop :=
  ∀ k x i z, P.value (P.extend k x) i = some z →
    ∃ j v y, G.edge i k j v ∧ P.value x j = some y ∧
      z + priceOf k x ≤ (m : ℤ) * v + y

/-- Covers either recurrence. Every claimed coordinate has a physical
path witness once the class graph is lifted. -/
theorem sound {m : ℕ} {fee : Flag → α → ℤ} {total : Flags → ℤ}
    (transfer : P.Transfer m fee) (zero : total [] = 0)
    (step : ∀ k t, total (k::t) = fee k (P.node t) + total t)
    (w : Flags) (i : ι) (z : ℤ) (h : P.value (P.node w) i = some z) :
    ∃ s, G.Accept i w s ∧ z + total w ≤ (m : ℤ) * s := by
  induction w generalizing i z with
  | nil =>
    obtain ⟨done,b⟩ := P.empty i z h
    exact ⟨0,⟨i,.nil _,done⟩,by simp [zero,b]⟩
  | cons k t ih =>
    obtain ⟨j,v,y,e,hv,pay⟩ := transfer k (P.node t) i z h
    obtain ⟨s,path,b⟩ := ih j y hv
    refine ⟨v+s,.cons e path,?_⟩
    rw [step, Int.natCast_add, mul_add]
    omega

structure Universal : Prop where
  check : P.Transfer 14 (fun k x => 5 * price k (P.positive x))
  initial : ∀ x, ∃ z, P.value x G.start = some z ∧ -43 ≤ z

theorem universal (h : P.Universal) (w : Flags) :
    ∃ s, G.Accept G.start w s ∧ Rate w s := by
  obtain ⟨z,v,b⟩ := h.initial (P.node w)
  have step : ∀ k t, 5 * budget (k::t) =
      5 * price k (P.positive (P.node t)) + 5 * budget t := by
    intro k t
    rw [budget,P.node_tag,mul_add]
  obtain ⟨s,path,r⟩ := P.sound (total := fun u => 5 * budget u) h.check
    (by simp [budget]) step w _ _ v
  refine ⟨s,path,?_⟩
  unfold Rate
  omega

end Profiles

/-- A constructor may optimize the graph in either direction and try extra
layouts. Only this lower comparison is needed for the first orientation. -/
def Dominates (solve : Solver) (G : Graph ι) : Prop :=
  ∀ (l n : ℕ) (ns : List ℕ) (r s : ℕ),
    G.Accept G.start ((n::ns).map flag) s → s ≤ (solve (spell l (n::ns) r)).score

theorem Profiles.hasRate {solve : Solver} (P : Profiles G α)
    (cert : P.Universal) (lower : Dominates solve G) : HasRate solve := by
  intro l n ns r
  obtain ⟨s,path,pay⟩ := P.universal cert ((n::ns).map flag)
  have := lower l n ns r s path
  unfold Rate at *
  omega

end Ratio
