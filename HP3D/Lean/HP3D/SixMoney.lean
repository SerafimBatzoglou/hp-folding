module

public import HP3D.SixService

/-! Split a six-level bid into its two return prices, internal row credit, and a transverse tangent. The retained part depends only on the chunk list. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows Parse
noncomputable section
namespace Accounts

def lineBase (n k q b d : ℝ) :=
  27/2*n+k-8*q-11*b+(q-k+d)+(2*b-2*k+q)+(b-k/2)

def tangent (u v n q m : ℝ) :=
  ((4*u+v)*q+(4*v+u)*m)/64-(2*u*u+u*v+2*v*v)*n/4096

def due (u v n k q b d : ℝ) :=
  lineBase n k q b d + tangent u v n q (b-k+q/2)

def row (u v : ℕ) (l : List Chunk) :=
  due u v (tally Chunk.n l) l.length (tally cuts l) (tally special l) (tally short l)

variable (u v r w : ℕ)

open Formula

theorem prices :
    (Bid.six u v r w).money .gap = r/1000000 ∧
    (Bid.six u v r w).money .plain = 0 ∧
    (Bid.six u v r w).money .streak = w/1000000 := by
  simp only [Bid.money,Bid.form,Formula.read,add_price,sub_price,mul_price]
  norm_num [Formula.price,Formula.run,z,eval,Field.value,inRun]
  ring_nf; trivial

set_option maxHeartbeats 800000 in
theorem kept_price (c : Chunk) :
    (Bid.six u v r w).money (.run c.m) =
      due u v c.n 1 (cuts c) (special c) (short c) - (r:ℝ)/1000000 := by
  have h := c.large
  have q : cuts c = Field.cuts.value c.m := c.counts
  rw [q]
  have n : c.n = columns c.m := ite_eq_left h
  simp only [Bid.money,Bid.form,Formula.read,add_price,sub_price,mul_price]
  simp only [Formula.price,Formula.run,z,eval,Field.value,inRun,h,ite_true,show c.m≠0 by omega,
    show c.m≠2 by omega,ite_false,n,special,short,due,lineBase,tangent]
  push_cast
  by_cases a : c.m=3 <;> by_cases b : c.m=4 <;> simp [a,b] <;> ring

theorem selected_total (p : Price) (s : List ℕ) :
    Runs.total s p = ((s.filter active).map (fun m => p (.run m))).sum := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    by_cases h : 3 ≤ m <;> simp [Runs.total,selected,active,h] at ih ⊢ <;> exact ih

theorem total_row (l : List Chunk) :
    (l.map (fun c => (Bid.six u v r w).money (.run c.m))).sum =
      row u v l - r/1000000*(l.length:ℝ) := by
  induction l with
  | nil => simp [row,tally,due,lineBase,tangent]
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,ih,kept_price]
    simp only [row,tally_cons,List.length_cons,due,lineBase,tangent]
    push_cast
    ring

theorem bill {l : Line} {p q a : Gaps} {rev : Bool} (h : Part (orient rev a) p l q) :
    income (Bid.six u v r w).money a = row u v l.chunks +
      ((r:ℝ)*(positives a-(l.chunks.length:ℝ)) + w*requests true (sizes 1 a))/1000000 := by
  have t := h.kept
  have y : Runs.total (sizes 1 a) (Bid.six u v r w).money =
      (l.chunks.map (fun c => (Bid.six u v r w).money (.run c.m))).sum := by
    rw [selected_total]
    cases rev
    · rw [show (sizes 1 a).filter active=l.feed from t,Line.feed,List.map_map]
      rfl
    simp only [orient,ite_true,Parse.reverse,List.filter_reverse] at t
    rw [← List.reverse_reverse ((sizes 1 a).filter active),t,Line.feed,List.map_reverse,
      List.sum_reverse,List.map_map]
    rfl
  obtain ⟨d,e,f⟩ := prices u v r w
  rw [income,y,total_row,d,e,f]
  ring

end Accounts
end

end Tiles

end HP3D.Profile.Runs
