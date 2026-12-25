module

public import HP3D.ExchangeMasks

/-! All four exchange tests, the two-safe pair and the final zero, with the original ordered coefficients. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Exchange
open Run Terminal

open Query
variable (L : Limit)
theorem second_rate : prob L secondTriple =
    Sample.neutral (fun i => pairCost nL one L.rate i * freq L.rate (!i) clear) := by
  let l : List Query := [⟨root,nL⟩,⟨same 1 0,one⟩,⟨same (-1) 0,clear⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,-1)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,meet,e,secondTriple,and_assoc,NL,below,same]),formula L h]
  apply congrArg Sample.neutral
  funext i
  simp [weight,rate,l,pairCost,freq,Move.scan,root,same,mul_assoc]

def rate (r : Rates) (i : Bool) := pairCost middle last r i +
  tripleCost middle checked empty r i + pairCost nL one r i * freq r (!i) clear +
  tripleCost nL afterD empty r i * freq r (!i) clear

theorem event_rate : prob L event = Sample.neutral (rate L.rate) := by
  have a : prob L firstPair = Sample.neutral (pairCost middle last L.rate) :=
    pair_prob L 0 _ _
  have b : prob L firstTriple = Sample.neutral (tripleCost middle checked empty L.rate) :=
    triple_prob L 0 (-1) _ _ _
  have d : prob L secondFour =
      Sample.neutral (fun i => tripleCost nL afterD empty L.rate i * freq L.rate (!i) clear) :=
    upstream_prob L 0 (-1) 0 _ _ _ _
  rw [split_event.count,split_mid.count,split_end.count,a,b,second_rate,d]
  unfold Sample.neutral rate
  ring

def exchangePrice (r : Rates) (i : Bool) := zeroPrice r i + 4*rate r i

theorem exchange : 7/2 + L.rate positive + Sample.neutral (exchangePrice L.rate)/2 ≤ L.Q := by
  have e := earned L
  rw [event_rate] at e
  unfold Sample.neutral exchangePrice at *
  linarith only [e]

end Exchange
end Scene
end
end HP3D.Profile
