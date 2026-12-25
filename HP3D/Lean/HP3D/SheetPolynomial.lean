module

public import HP3D.RelayPolynomial

/-! The full 346-term bound on the unit circulation of the joint scan history graph. -/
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

namespace Lateral
open Scene.Side.Table

def terms (r : Rule) (i : Bool) : Poly.Polynomial :=
  [(2*r.points,[(i,src r),(!i,dstNo r)] ++
    (if r.gate = .any then [] else [(i,gateNo r.gate)]) ++
    [(!i,96+r.fixed.toNat),(i,98+r.fixed.toNat)])]

theorem priced (L : Limit) :
    Poly.value (counts L) (Poly.pack rules terms) =
      Poly.total (fun i => ∑ r ∈ rules.toFinset, (r.points:ℝ)*r.product L.rate i) := by
  have p := Poly.pack_eq (counts L) rules terms rules.toFinset 1
    (fun r i => (r.points:ℝ)*r.product L.rate i) nodup rfl
  simp only [one_mul] at p
  apply p
  intro r h i
  rw [reading r h,terms,product]
  split_ifs <;>
    simp only [Poly.value,Poly.mono,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast] <;> ring

end Lateral

namespace Poly
open Scene.Side.Table (rules)

def sheet := fixed ++ pack Pair.items Pair.terms ++ pack Even.items Even.terms ++
  pack Relay.items Relay.transfer ++ pack Relay.moves Relay.terms ++ pack rules Lateral.terms

theorem complete (L : Limit) :
    value (counts L) sheet = total (Scene.Side.Table.price L.rate) := by
  simp only [sheet,join,fixed_eq,Pair.priced,Even.priced,Relay.transfer_eq,Relay.bypass_eq,
    Lateral.priced,total,Scene.Side.Table.price,Bypass.price,Transfer.price,EvenRun.price,
    Isolated.price]
  ring

theorem offer (L : Limit) :
    28 + 8*L.rate positive + value (counts L) sheet ≤ 8*L.Q := by
  have h := Scene.Side.Table.sheet L
  rw [complete,total]
  unfold Sample.neutral at h
  linarith only [h]

def number : ℕ → ℕ
  | 190 => 5
  | 191 => 43
  | 192 => 7
  | 193 => 27
  | 194 | 195 => 1
  | 196 | 197 => 17
  | n => n

def column (i : Bool) (n : ℕ) :=
  let k := number n
  if k < 286 then 24+286*i.toNat+k else 310+92*i.toNat+k

def indices := (sheet.flatMap fun t => t.2.map Prod.snd).eraseDups
def validTerm (t : Term) :=
  decide (t.2.length ≤ 5) && t.2.all fun k => decide (k.2 < 306)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem size :
    sheet.length = 346 ∧ sheet.all validTerm = true ∧
    (indices.map number).eraseDups.length = 161 := by decide +kernel

end Poly

end Mask
end Local
end
end HP3D.Profile
