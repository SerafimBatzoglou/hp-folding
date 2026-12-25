module

public import HP3D.SideTotal

/-! Average independent offsets on the five distinct rows. An unrestricted guard has frequency exactly one. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

namespace Table

def Rule.sourceTest (r : Rule) := test fun b => r.source == src b
def Rule.targetTest (r : Rule) := test fun b => r.target (dst b)
def Rule.guardTest (r : Rule) := test fun b => r.gate.passes (grd b)

def Rule.product (r : Rule) (f : Rates) (i : Bool) :=
  freq f i r.sourceTest * freq f (!i) r.targetTest *
  (if r.gate = .any then 1 else freq f i r.guardTest) *
  freq f (!i) (nearMask r.fixed) * freq f i (farMask r.fixed)

theorem unrestricted (L : Limit) (i : Bool) {r : Rule} (h : r.gate = .any) :
    freq L.rate i r.guardTest = 1 := by
  have e (t : Sample) : t.overall (oriented i r.guardTest) = 1 := by
    have u : oriented i r.guardTest = fun _ _ => true := by
      funext a n
      cases i <;> simp [Rule.guardTest,test,oriented,Profile.opposite,h,Gate.passes]
    rw [u]
    simp [Sample.overall,Profile.mean,Profile.count,t.len_pos.ne']
  exact tendsto_nhds_unique (L.tends _) (by simp only [e]; exact tendsto_const_nhds)

open Query
theorem rate (L : Limit) (r : Rule) :
    prob L r.hit = Sample.neutral (r.product L.rate) := by
  let l : List Query := [⟨root,r.sourceTest⟩,⟨below,r.targetTest⟩,⟨same 2 0,r.guardTest⟩,
    ⟨below.inverse,nearMask r.fixed⟩,⟨same (-2) 0,farMask r.fixed⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,2),(false,-1),(false,-2)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq,below.combine below,below.inverse.combine below.inverse] with z a b c
    change low (low z) = (same 2 0).go z at b
    change above (above z) = (same (-2) 0).go z at c
    simp only [occurs,l,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,asks,a,← b,← c,Rule.hit,admitted,Rule.sourceTest,Rule.targetTest,Rule.guardTest,
      test_iff,beq_iff_eq,readS,readT,readG,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  have a : (if r.gate = .any then 1 else freq L.rate i r.guardTest) =
      freq L.rate i r.guardTest := by
    split
    next d => exact (unrestricted L i d).symm
    rfl
  rw [Rule.product,a]
  simp [weight,Query.rate,l,freq,Move.scan,root,same,Move.inverse,below,mul_assoc]

def price (f : Rates) (i : Bool) := Bypass.price f i +
  ∑ r ∈ rules.toFinset, (r.points:ℝ)*r.product f i

theorem price_eq (L : Limit) :
    Sample.neutral (price L.rate) = Sample.neutral (Bypass.price L.rate) + mean L total := by
  rw [show mean L total = _ from (sum_mean rules.toFinset L).2]
  have d (r : Rule) : (r.points:ℝ)*prob L r.hit =
      Sample.neutral (fun i => (r.points:ℝ)*r.product L.rate i) := by
    rw [rate]; unfold Sample.neutral; ring
  simp_rw [d]
  rw [← product_sum rules.toFinset (fun r i => (r.points:ℝ)*r.product L.rate i)]
  unfold Sample.neutral price
  ring

theorem sheet (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (price L.rate)/2 ≤ L.Q := by
  rw [price_eq]
  linarith only [improvement (admissible L) L]

end Table

end Side
end Scene
end
end HP3D.Profile
