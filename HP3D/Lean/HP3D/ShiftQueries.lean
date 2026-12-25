module

public import HP3D.ShiftPhase

/-! The upstream absence strengthens an existing mask. Each opposite-face discount introduces one distinct row. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Bypass
open Run Terminal Trade EvenRun Extension Transfer Way

open Query
def twoFree := bothAt Exchange.clear (after Exchange.clear)
def upperMask (n : ℕ) := bothAt (upstream n) twoFree

theorem two_read : ∀ᶠ z in bulk, sees twoFree z ↔ ¬D z ∧ ¬D (next z) := by
  filter_upwards [next_test] with z a
  rw [twoFree,signal_and,← a,Exchange.clear,signal_not,signal_not]

theorem top_read : ∀ᶠ z in bulk, ∀ c, restrict (opportunity c) Bond.vacantUp z ↔
    meet below.inverse (pair c) (sees (upperMask c.1)) z := by
  filter_upwards [below.inverse.via two_read,Bond.behind] with z u v c
  unfold restrict opportunity Bond.vacantUp meet upperMask
  rw [signal_and,u,show next (below.inverse.go z) = slant.inverse.go z from v,and_assoc]

theorem side_read : ∀ᶠ z in bulk, Bond.vacantSide z ↔ sees twoFree ((other flat).go z) := by
  filter_upwards [(other flat).via two_read,Bond.sideways] with z a b
  rw [a,show next ((other flat).go z) = (other tilt).go z from b]; rfl

theorem high_read (z : Scene) :
    Bond.vacantHigh z ↔ sees Exchange.clear ((other high).go z) := (signal_not ..).symm

def weight3 (c : Code) (a : Test) (r : Rates) (i : Bool) :=
  pairCost (request c) (availableAt c) r i * freq r (!i) a
def base (c : Code) := weight3 c (upstream c.1)

variable (L : Limit) (c : Code)
theorem three (a : Test) : prob L (meet below.inverse (pair c) (sees a)) =
    Sample.neutral (weight3 c a L.rate) := by
  let l : List Query := [⟨root,request c⟩,⟨below,availableAt c⟩,⟨below.inverse,a⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,-1)].Nodup
    decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,meet,e,pair,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  simp [weight,Query.rate,l,weight3,pairCost,freq,Move.scan,root,below,Move.inverse,mul_assoc]

theorem four (w : Way) (a : Test) :
    prob L (meet (other w) (opportunity c) (sees a)) =
    Sample.neutral (fun i => base c L.rate i * freq L.rate (switch w i) a) := by
  let l : List Query := [⟨root,request c⟩,⟨below,availableAt c⟩,
    ⟨below.inverse,upstream c.1⟩,⟨other w,a⟩]
  have h : free l := by
    change [((false,0):Bool × ℤ),(false,1),(false,-1),(true,(other w).dz)].Nodup
    cases w <;> decide
  rw [prob_iff L _ (occurs l) (by
    filter_upwards [root_eq] with z e
    simp [occurs,l,asks,meet,e,opportunity,pair,and_assoc]),formula L h]
  apply congrArg Sample.neutral
  funext i
  cases w <;> simp [weight,Query.rate,l,base,weight3,pairCost,freq,Move.scan,root,below,
    Move.inverse,other,switch,mul_assoc]

end Bypass
end Scene
end
end HP3D.Profile
