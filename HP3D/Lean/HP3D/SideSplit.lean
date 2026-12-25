module

public import HP3D.SideSelection

/-! Cover both requests at a real pair start. Pay a shifted bypass out of its reserve, and refund four units when replacing an exchange. -/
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

variable {f : Field} {z : Scene}
theorem retained_budget (n : ¬takeSide f z) :
    net (takeSide f) (keepSwap f) z = edges Bypass.remaining z := by
  simp [net,edges,sideNet,restrict,keepSwap,flag,n]

theorem selected_budget (t : takeSide f z) :
    net (takeSide f) (keepSwap f) z = 6 - 4*flag S z := by
  simp [net,edges,sideNet,restrict,keepSwap,flag,t]

theorem exchange_cap (z : Scene) : edges Bypass.remaining z ≤ 4 := by
  unfold edges
  linarith only [flag_le Bypass.remaining z]

theorem no_exchange (n : ¬Exchange.event z) : edges Bypass.remaining z = 0 := by
  have d : ¬Bypass.remaining z := fun x => n x.1.1
  simp [edges,flag,d]

variable (h : Admissible f)
include h

theorem split_cap : ∀ᶠ z in bulk, erased z →
    adjusted f z + edges Bypass.remaining z ≤
      2*flag Bypass.event z + net (takeSide f) (keepSwap f) z := by
  filter_upwards [partner h,h.2.2,Exchange.flags,bypass_flags] with z a b x y d
  have u : adjusted f z ≤ f z + carry f z := by
    unfold adjusted
    linarith only [(carry_bounds h (p z)).1]
  have t : 0 ≤ 2*flag Bypass.event z := by unfold flag; split <;> norm_num
  by_cases g : 0 < f (next z)
  · obtain ⟨w,_,s,z',r,_⟩ := a d g
    have m : takeSide f z := ⟨d,.inr g,fun j => r (.inr j)⟩
    have l : f z ≤ 3 := by
      by_cases e : 0 < f z
      · exact (b e).share w
      linarith only [e]
    rw [no_exchange z',selected_budget m,flag_off s]
    linarith only [u,l,(carry_bounds h z).2,t]
  have j : carry f z ≤ 0 := by
    rw [carry,ite_eq_left d]
    exact (min_le_right ..).trans (le_of_not_gt g)
  by_cases e : 0 < f z
  · have l := b e
    by_cases v : Bypass.event z
    · rw [retained_budget (show ¬takeSide f z from fun k => k.2.2 v),flag_on v]
      have k := (y v).1.elim l.single l.exchanged
      linarith only [u,k,j]
    rw [selected_budget (show takeSide f z from ⟨d,.inl e,v⟩)]
    by_cases s : S z
    · rw [flag_on s,no_exchange (show ¬Exchange.event z from fun k => (x k).2.1 s)]
      linarith only [t,u,j,l.single s]
    rw [flag_off s]
    by_cases o : Exchange.event z
    · linarith only [t,u,j,l.exchanged o,exchange_cap z]
    rw [no_exchange o]
    linarith only [t,u,j,l.cap]
  rw [retained_budget (show ¬takeSide f z from fun k => k.2.1.elim e g)]
  linarith only [t,u,j,e]


end Side
end Scene
end
end HP3D.Profile
