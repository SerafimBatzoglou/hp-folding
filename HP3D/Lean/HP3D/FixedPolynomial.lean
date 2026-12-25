module

public import HP3D.Polynomial

/-! Expand the fixed part of the sheet estimate through the trades of length three and four. -/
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

set_option maxHeartbeats 2000000
set_option maxRecDepth 2400

def repairs : Polynomial := [
  (18,[(false,5),(false,9),(true,5)]),
  (10,[(false,6),(false,9),(true,5)]),
  (-8,[(false,5),(false,9),(true,5),(true,5)]),
  (-4,[(false,6),(false,9),(true,5),(true,5)]),
  (-8,[(false,5),(false,5),(false,9),(true,1),(true,5)]),
  (-4,[(false,1),(false,5),(false,9),(true,5),(true,5)]),
  (18,[(false,5),(true,5),(true,9)]),
  (10,[(false,5),(true,6),(true,9)]),
  (-8,[(false,5),(false,5),(true,5),(true,9)]),
  (-4,[(false,5),(false,5),(true,6),(true,9)]),
  (-8,[(false,1),(false,5),(true,5),(true,5),(true,9)]),
  (-4,[(false,5),(false,5),(true,1),(true,5),(true,9)]),
  (18,[(false,5),(false,17),(true,15)]),
  (10,[(false,6),(false,17),(true,15)]),
  (-8,[(false,5),(false,17),(true,5),(true,15)]),
  (-4,[(false,6),(false,17),(true,5),(true,15)]),
  (-8,[(false,5),(false,5),(false,17),(true,1),(true,15)]),
  (-4,[(false,1),(false,5),(false,17),(true,5),(true,15)]),
  (18,[(false,5),(false,17),(true,16)]),
  (10,[(false,6),(false,17),(true,16)]),
  (-8,[(false,5),(false,17),(true,5),(true,16)]),
  (-4,[(false,6),(false,17),(true,5),(true,16)]),
  (-8,[(false,5),(false,5),(false,17),(true,1),(true,16)]),
  (-4,[(false,1),(false,5),(false,17),(true,5),(true,16)]),
  (18,[(false,15),(true,5),(true,17)]),
  (10,[(false,15),(true,6),(true,17)]),
  (-8,[(false,5),(false,15),(true,5),(true,17)]),
  (-4,[(false,5),(false,15),(true,6),(true,17)]),
  (-8,[(false,1),(false,15),(true,5),(true,5),(true,17)]),
  (-4,[(false,5),(false,15),(true,1),(true,5),(true,17)]),
  (18,[(false,16),(true,5),(true,17)]),
  (10,[(false,16),(true,6),(true,17)]),
  (-8,[(false,5),(false,16),(true,5),(true,17)]),
  (-4,[(false,5),(false,16),(true,6),(true,17)]),
  (-8,[(false,1),(false,16),(true,5),(true,5),(true,17)]),
  (-4,[(false,5),(false,16),(true,1),(true,5),(true,17)]),
  (24,[(false,6),(false,19),(true,18)]),
  (-12,[(false,6),(false,19),(true,5),(true,18)]),
  (-8,[(false,5),(false,6),(false,19),(true,1),(true,18)]),
  (-4,[(false,1),(false,6),(false,19),(true,5),(true,18)]),
  (24,[(false,18),(true,6),(true,19)]),
  (-12,[(false,5),(false,18),(true,6),(true,19)]),
  (-8,[(false,1),(false,18),(true,5),(true,6),(true,19)]),
  (-4,[(false,5),(false,18),(true,1),(true,6),(true,19)])]

def repairsCost (r : Rates) (i : Bool) :=
  netPrice firstD (lead true) firstD emptyTwo r i +
  netPrice firstD (lead true) (donorMask false) Scene.empty r i +
  netPrice firstD (lead true) (donorMask true) Scene.empty r i +
    (netPrice (lead true) (lead true) Release.longStart Release.safePos r i -
      2*tripleCost (lead true) Release.longStart Release.safePos r i)

theorem repairs_eq (L : Limit) : value (counts L) repairs = total (repairsCost L.rate) := by
  simp only [total,repairsCost,netPrice,
    tripleCost,pairCost,m1,m5,m6,m9,m15,m16,m17,m18,m19]
  simp only [repairs,value,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,Int.cast_neg,Int.cast_ofNat,Bool.not_true,Bool.not_false]
  ring

def forced : Polynomial := [
  (2,[(false,27),(false,32),(true,27)]),
  (2,[(false,19),(false,27),(true,28)]),
  (4,[(false,1),(false,5),(true,30)]),
  (4,[(false,5),(false,7),(true,31)]),
  (2,[(false,29),(false,29),(true,7),(true,7)]),
  (3,[(false,27),(false,29),(true,7),(true,33)]),
  (4,[(false,5),(false,29),(true,7),(true,19)]),
  (1,[(false,27),(false,27),(true,33),(true,33)]),
  (3,[(false,5),(false,27),(true,19),(true,33)]),
  (4,[(false,7),(false,29),(true,7),(true,29)]),
  (4,[(false,5),(false,7),(true,19),(true,29)]),
  (4,[(false,19),(false,29),(true,5),(true,7)]),
  (2,[(false,27),(true,27),(true,32)]),
  (2,[(false,28),(true,19),(true,27)]),
  (4,[(false,30),(true,1),(true,5)]),
  (4,[(false,31),(true,5),(true,7)]),
  (2,[(false,7),(false,7),(true,29),(true,29)]),
  (3,[(false,7),(false,33),(true,27),(true,29)]),
  (4,[(false,7),(false,19),(true,5),(true,29)]),
  (1,[(false,33),(false,33),(true,27),(true,27)]),
  (3,[(false,19),(false,33),(true,5),(true,27)])]

def forcedCost (r : Rates) (i : Bool) := Run.samePrice r i + Run.sidePrice r i

theorem forced_eq (L : Limit) : value (counts L) forced = total (forcedCost L.rate) := by
  simp only [total,forcedCost,Run.samePrice,Run.sidePrice,
    tripleCost,pairCost,m1,m5,m7,m19,m27,m28,m29,m30,m31,m32,m33]
  simp only [forced,value,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,Int.cast_ofNat,Bool.not_true,Bool.not_false]
  ring

def caps : Polynomial := [
  (10,[(false,9),(false,36),(true,5)]),
  (18,[(false,9),(false,37),(true,5)]),
  (10,[(false,5),(true,9),(true,36)]),
  (18,[(false,5),(true,9),(true,37)]),
  (10,[(false,17),(false,36),(true,15)]),
  (18,[(false,17),(false,37),(true,15)]),
  (10,[(false,17),(false,36),(true,16)]),
  (18,[(false,17),(false,37),(true,16)]),
  (10,[(false,15),(true,17),(true,36)]),
  (18,[(false,15),(true,17),(true,37)]),
  (10,[(false,16),(true,17),(true,36)]),
  (18,[(false,16),(true,17),(true,37)]),
  (10,[(false,19),(false,36),(true,18)]),
  (10,[(false,18),(true,19),(true,36)])]

def capsCost (r : Rates) (i : Bool) :=
  5*(Terminal.accessPrice Terminal.n₁ r i +
    tripleCost Terminal.n₁ Release.longStart Release.safePos r i) +
  9*Terminal.accessPrice Terminal.nL r i

theorem caps_eq (L : Limit) : value (counts L) caps = total (capsCost L.rate) := by
  simp only [total,capsCost,Terminal.accessPrice,
    tripleCost,pairCost,m5,m9,m15,m16,m17,m18,m19,m36,m37]
  simp only [caps,value,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,Int.cast_ofNat,Bool.not_true,Bool.not_false]
  ring

def last : Polynomial := [
  (8,[(false,27),(true,38)]),
  (8,[(false,17),(false,27),(true,39)]),
  (18,[(false,2),(false,17),(true,40)]),
  (10,[(false,10),(true,41)]),
  (8,[(false,37),(true,42),(true,44)]),
  (8,[(false,17),(false,37),(true,43),(true,44)]),
  (8,[(false,38),(true,27)]),
  (8,[(false,39),(true,17),(true,27)]),
  (18,[(false,40),(true,2),(true,17)]),
  (10,[(false,41),(true,10)]),
  (8,[(false,42),(false,44),(true,37)]),
  (8,[(false,43),(false,44),(true,17),(true,37)]),
  (10,[(false,9),(false,12),(true,28)]),
  (10,[(false,20),(true,45)]),
  (10,[(false,28),(true,9),(true,12)]),
  (10,[(false,45),(true,20)])]

def lastCost (r : Rates) (i : Bool) :=
  9*tripleCost doubleD Terminal.finalSlot Scene.empty r i +
  5*pairCost Terminal.exactlyTwo Terminal.bothSafe r i +
  4*Exchange.rate r i + 5*Trade.rates r i

theorem last_eq (L : Limit) : value (counts L) last = total (lastCost L.rate) := by
  simp only [total,lastCost,Exchange.rate,Trade.rates,
    tripleCost,pairCost,m2,m9,m10,m12,m17,m20,m27,m28,m37,m38,m39,m40,m41,m42,m43,m44,m45]
  simp only [last,value,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.prod_cons,List.prod_nil,Int.cast_ofNat,Bool.not_true,Bool.not_false]
  ring

def fixed := initial ++ repairs ++ forced ++ caps ++ last

theorem fixed_eq (L : Limit) :
    value (counts L) fixed = total (Trade.price L.rate) := by
  have h (i : Bool) : Trade.price L.rate i =
      firstPrice L.rate i + repairsCost L.rate i + forcedCost L.rate i +
      capsCost L.rate i + lastCost L.rate i := by
    unfold Trade.price Exchange.exchangePrice Terminal.zeroPrice Terminal.endPrice
      Run.forcedPrice repairPrice firstPrice repairsCost forcedCost capsCost lastCost
    ring
  simp only [fixed,join,initial_eq,repairs_eq,forced_eq,caps_eq,last_eq,total,h]
  ring

end Poly

end Mask
end Local
end
end HP3D.Profile
