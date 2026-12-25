module

public import HP3D.WindowFixed

/-! Signed monomials in units of one eighth of a contact. Separate the tabulated terms into small algebraic identities. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Poly

abbrev Term := ℤ × List (Bool × ℕ)
abbrev Polynomial := List Term
def mono (w : Values) (t : Term) : ℝ :=
  t.1 * (t.2.map fun k => w k.1 k.2).prod
def value (w : Values) (p : Polynomial) := (p.map (mono w)).sum

theorem join (w : Values) (p q : Polynomial) :
    value w (p ++ q) = value w p + value w q := by simp [value]
def total (f : Bool → ℝ) := 2*(f false + f true)

set_option maxHeartbeats 1500000

def initial : Polynomial := [
  (-28,[(false,0),(true,1)]),
  (-8,[(false,4),(true,1)]),
  (18,[(false,2),(true,3)]),
  (18,[(false,5),(true,7)]),
  (10,[(false,6),(true,7)]),
  (4,[(false,5),(false,8),(true,5)]),
  (4,[(false,6),(false,8),(true,6)]),
  (4,[(false,6),(false,8),(true,5)]),
  (4,[(false,5),(false,5),(true,8),(true,8)]),
  (4,[(false,5),(false,8),(true,5),(true,8)]),
  (-28,[(false,1),(true,0)]),
  (-8,[(false,1),(true,4)]),
  (18,[(false,3),(true,2)]),
  (18,[(false,7),(true,5)]),
  (10,[(false,7),(true,6)]),
  (4,[(false,5),(true,5),(true,8)]),
  (4,[(false,6),(true,6),(true,8)]),
  (4,[(false,5),(true,6),(true,8)]),
  (4,[(false,8),(false,8),(true,5),(true,5)]),
  (4,[(false,8),(false,18),(true,18)]),
  (4,[(false,18),(true,8),(true,18)])]

def firstPrice (r : Rates) (i : Bool) := edgePrice r i + bypassPrice r i - pairPrice r i

theorem initial_eq (L : Limit) : value (counts L) initial = total (firstPrice L.rate) := by
  simp only [total,firstPrice,edgePrice,bypassPrice,pairPrice,priceAt,show duo = fun r i a b => pairCost a b r i from rfl,separate,
    tripleCost,pairCost,m0,m1,m2,m3,m4,m5,m6,m7,m8,m18]
  simp only [initial,value,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,Int.cast_neg,Int.cast_ofNat,Bool.not_true,Bool.not_false]
  ring

end Poly

end Mask
end Local
end
end HP3D.Profile
