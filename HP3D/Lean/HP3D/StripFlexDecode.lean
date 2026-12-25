module

public import HP3D.StripFlexSale

/-! The extended records give one doubled exit, a slot and position for a paid pair, or a mask of interior cuts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def indexOf (u : ℕ) := (u >>> 25)%512
def rankOf (u : ℕ) := (u >>> 34)%2048
def position (u : ℕ) := (u >>> 45)%16
def lengthOf (u : ℕ) := (u >>> 34)%32
def cutsOf (u : ℕ) := (u >>> 39)%134217728

def longer (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let j := indexOf u
  let r := Data.chart j
  if decide (j<350 ∧ 0<h.n) && r.recognize (prev h) then
    sale (sideOf j) (rowOf j) (r.n+1) (r.get x) u (netLast h x)
  else none

def premiumPair (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let j := indexOf u
  let r := Data.chart j
  let k := rankOf u
  let i := position u
  if decide (j<350) && matchPair catalog h (rowOf j) k r.n i then
    sale (sideOf j) (rowOf j) (r.n+1) (r.get x) u (netPair catalog h (rowOf j) k r.n i)
  else none

def stretch (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let j := indexOf u
  let r := Data.chart j
  let n := lengthOf u
  let m := cutsOf u
  if decide (j<350) && matchArch r h n m then
    sale (sideOf j) (rowOf j) n (r.get x) u (netArch h n m)
  else none

variable {h : Tape} {x : Bool} {b : Lane.Bid} {u : ℕ}

theorem longer_ok (c : longer h x u = some b) : Backed Data.side h x b := by
  simp only [longer] at c
  split at c
  · rename_i g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨s,m,e,l,k,z⟩ := Data.verified.read g.1.1 x
    exact sale_ok m m z (takesLast (Data.book.row m) (light.lim m) e l k g.1.2 g.2 x) c
  contradiction

theorem premium_ok (c : premiumPair h x u = some b) : Backed Data.side h x b := by
  simp only [premiumPair] at c
  split at c
  · rename_i g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨s,m,e,_,_,z⟩ := Data.verified.read g.1 x
    exact sale_ok m m z (takesPair Data.book accurate m (light.lim m) e g.2 x) c
  contradiction

theorem stretch_ok (c : stretch h x u = some b) : Backed Data.side h x b := by
  simp only [stretch] at c
  split at c
  · rename_i g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨s,m,e,l,k,z⟩ := Data.verified.read g.1 x
    exact sale_ok m m z (takesArch (Data.book.row m) (light.lim m) e l k g.2 x) c
  contradiction

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
