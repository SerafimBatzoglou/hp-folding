module

public import HP3D.WindowDecision

/-! Remaining side masks. Keep separate views for distinct physical predicates even when the certificate uses one column. -/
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

def cleared := both (both (inv lng) (inv (step d)))
  (inv (both (both one (back d)) (back (back d))))
def near (b : Bool) := both (both vacant (either (step vacant) (step one)))
  (either (lit b) (back vacant))
def far (b : Bool) := both (both cleared (step cleared)) (either (lit b) (back cleared))

def gate : Gate → Expr
  | .any => lit true
  | .center => m
  | .before => back m
  | .after => step m
  | .emptyBefore => back vacant
  | .emptyAfter => step vacant
  | .emptyHere => vacant
  | .runEnd => both (back m) vacant
  | .block => either (back m) m
  | .vacancy => both (either (back m) m) (inv safe)
  | .vertical => either (both m u) (both (back m) vacant)

theorem gate_read (r : Rule) : (gate r.gate).input = r.guardTest := by
  obtain ⟨s,t,b,g,k⟩ := r
  cases g <;> rfl

def src (r : Rule) :=
  match r.source with
  | .laterD => if r.region = Region.main then 100 else 193
  | .firstD => 101
  | .laterA => if r.region = Region.busy ∨ r.region = Region.afterD ∨ r.region = Region.fresh then 155 else 102
  | .firstA => if r.region = Region.busy ∨ r.region = Region.afterD then 154 else 103
  | .laterW => 104
  | .firstW => 105
  | .off => 198

def dstNo (r : Rule) :=
  match r.region with
  | .main => 106 + rules.idxOf r
  | .owner => 143
  | .freeOwner => 144
  | .lateLong => 145
  | .firstLong => 146
  | .firstOne => 147
  | .endAfter => 148
  | .endOther => 149
  | .alone => 156
  | .busy => 157
  | .first => 190
  | .afterD => 191
  | .fresh => 192

def gateNo : Gate → ℕ
  | .center => 1
  | .emptyHere => 17
  | .runEnd => 150
  | .block => 151
  | .vacancy => 152
  | .vertical => 153
  | .before => 194
  | .after => 195
  | .emptyBefore => 196
  | .emptyAfter => 197
  | .any => 199

def fixedRule (t : Region) : Rule := ⟨.off,t,false,.any,0⟩
def mainAt (j : ℕ) := rules[j-106]?.getD (fixedRule .main)
def fixedDest (t : Region) := destination (fixedRule t).target

def side : ℕ → Expr
  | 96 => near false
  | 97 => near true
  | 98 => far false
  | 99 => far true
  | 100 | 193 => origin .laterD
  | 101 => origin .firstD
  | 102 | 155 => origin .laterA
  | 103 | 154 => origin .firstA
  | 104 => origin .laterW
  | 105 => origin .firstW
  | 143 => fixedDest .owner
  | 144 => fixedDest .freeOwner
  | 145 => fixedDest .lateLong
  | 146 => fixedDest .firstLong
  | 147 => fixedDest .firstOne
  | 148 => fixedDest .endAfter
  | 149 => fixedDest .endOther
  | 150 => gate .runEnd
  | 151 => gate .block
  | 152 => gate .vacancy
  | 153 => gate .vertical
  | 156 => fixedDest .alone
  | 157 => fixedDest .busy
  | 190 => fixedDest .first
  | 191 => fixedDest .afterD
  | 192 => fixedDest .fresh
  | 194 => gate .before
  | 195 => gate .after
  | 196 => gate .emptyBefore
  | 197 => gate .emptyAfter
  | 198 => origin .off
  | 199 => gate .any
  | j => destination (mainAt j).target

def view (k : ℕ) : View :=
  ⟨side k,if k = 194 ∨ k = 196 then 4 else if k = 195 ∨ k = 197 then 2 else 3⟩

theorem main_range (r : Rule) (h : r ∈ rules.toFinset) (q : r.region = Region.main) :
    106 ≤ dstNo r ∧ dstNo r < 143 := by
  have k : rules.all (fun p => decide (p.region ≠ .main ∨ rules.idxOf p < 37)) := by decide +kernel
  have v := of_decide_eq_true (List.all_eq_true.mp k r (List.mem_toFinset.mp h))
  have := v.resolve_left (not_not.mpr q)
  simp only [dstNo,q]
  omega

theorem main_eq (r : Rule) (h : r ∈ rules.toFinset) (q : r.region = Region.main) :
    mainAt (dstNo r) = r := by
  have v := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp h)
  simp only [mainAt,dstNo,q,Nat.add_sub_cancel_left,List.getElem?_eq_getElem v,
    List.getElem_idxOf v,Option.getD_some]

end Lateral

end Mask
end Local
end
end HP3D.Profile
