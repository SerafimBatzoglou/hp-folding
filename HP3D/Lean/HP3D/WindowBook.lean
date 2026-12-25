module

public import HP3D.WindowLateral

/-! The numbered expressions, including temporary names for side predicates that must be compared separately to the compressed columns. -/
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

def book (k : ℕ) : View :=
  if k < 46 ∨ k = 62 then basic k else
  if k < 62 then Pair.view k else
  if k < 72 then Relay.view k else
  if k < 158 then Lateral.view k else
  if k < 190 then Even.view k else
  if k < 200 then Lateral.view k else
  if 286 ≤ k then Relay.shiftView k else ⟨lit false,3⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded : ∀ i : Fin 306, (book i.val).valid := by decide +kernel

abbrev Values := Bool → ℕ → ℝ
def counts (L : Limit) : Values := fun b n => (book n).read L b

theorem identifies {k : ℕ} {t : Test} (e : (book k).expr.input = t) (h : k < 306)
    (L : Limit) (b : Bool) : freq L.rate b t = counts L b k :=
  View.rate e (bounded ⟨k,h⟩) L b

namespace Lateral
open Scene.Side.Table

theorem origin_eq (r : Rule) : (book (src r)).expr = origin r.source := by
  obtain ⟨s,t,b,g,k⟩ := r
  cases s <;> simp only [src] <;> (try split_ifs) <;> rfl

theorem main_lookup {n : ℕ} (lo : 106 ≤ n) (hi : n < 143) :
    (book n).expr = destination (mainAt n).target := by
  have h : ∀ i : Fin 37, (book (106+i.val)).expr =
      destination (mainAt (106+i.val)).target := by
    intro i
    fin_cases i <;> rfl
  simpa only [show 106+(n-106) = n by omega] using h ⟨n-106,by omega⟩

theorem dest_eq (r : Rule) (h : r ∈ rules.toFinset) :
    (book (dstNo r)).expr = destination r.target := by
  by_cases q : r.region = Region.main
  · obtain ⟨a,b⟩ := main_range r h q
    rw [main_lookup a b,main_eq r h q]
  obtain ⟨s,t,b,g,k⟩ := r
  cases t
  · exact False.elim (q rfl)
  all_goals rfl

theorem src_bound (r : Rule) : src r < 306 := by
  obtain ⟨s,t,b,g,k⟩ := r
  cases s <;> simp only [src] <;> (try split_ifs) <;> decide

theorem dst_bound (r : Rule) (h : r ∈ rules.toFinset) : dstNo r < 306 := by
  by_cases q : r.region = Region.main
  · exact lt_trans (main_range r h q).2 (by decide)
  obtain ⟨s,t,b,g,k⟩ := r
  cases t
  · exact False.elim (q rfl)
  all_goals simp [dstNo]

theorem gate_eq (r : Rule) : (book (gateNo r.gate)).expr = gate r.gate := by
  cases r.gate <;> rfl

def product (r : Rule) (w : Values) (i : Bool) :=
  w i (src r) * w (!i) (dstNo r) *
  (if r.gate = .any then 1 else w i (gateNo r.gate)) *
  w (!i) (96 + r.fixed.toNat) * w i (98 + r.fixed.toNat)

theorem reading (r : Rule) (h : r ∈ rules.toFinset) (L : Limit) (i : Bool) :
    r.product L.rate i = product r (counts L) i := by
  have g : gateNo r.gate < 306 := by cases r.gate <;> decide
  have a (b : Bool) : freq L.rate (!i) (nearMask b) = counts L (!i) (96+b.toNat) := by
    cases b <;> apply identifies <;> first | rfl | decide
  have b (t : Bool) : freq L.rate i (farMask t) = counts L i (98+t.toNat) := by
    cases t <;> apply identifies <;> first | rfl | decide
  rw [Rule.product,product,identifies (by rw [origin_eq,origin_read]) (src_bound r),
    identifies (by rw [dest_eq r h,dest_read]) (dst_bound r h),
    identifies (by rw [gate_eq,gate_read]) g,a,b]

end Lateral

end Mask
end Local
end
end HP3D.Profile
