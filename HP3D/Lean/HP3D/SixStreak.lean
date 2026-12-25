module

public import HP3D.SixPanel

/-! Between successive retained runs a streak starts exactly once if the intervening string contains any HH. Its mass counts every skipped run. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

variable {w : Gaps} {s : List ℕ}

theorem ShortRuns.mass (h : ShortRuns s) : s.length ≤ s.sum := by
  induction s with
  | nil => exact le_rfl
  | cons m l ih =>
    have d := h m List.mem_cons_self
    have e := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    rw [List.length_cons,List.sum_cons]
    omega

theorem ShortRuns.value (h : ShortRuns s) (b : Bool) :
    requests b s = if b=true ∧ s.length < s.sum then 1 else 0 := by
  induction s generalizing b with
  | nil => simp [requests]
  | cons m l ih =>
    have d := h m List.mem_cons_self
    have e : ShortRuns l := fun _ a => h _ (List.mem_cons_of_mem _ a)
    have t := e.mass
    rw [requests,ih e,List.length_cons,List.sum_cons]
    rcases show m=1 ∨ m=2 by omega with rfl|rfl <;>
      cases b <;> simp [ask,nextBit,active,nonsingle] <;> first | omega | split_ifs <;> omega

theorem separated {l r : List ℕ} (h : ∀ b, requests b r = requests true r)
    (b : Bool) : requests b (l++r) = requests b l + requests true r := by
  induction l generalizing b with
  | nil => simpa [requests] using h b
  | cons m l ih =>
    rw [List.cons_append,requests,ih,requests,Nat.add_assoc]

theorem reset {m : ℕ} (h : 3 ≤ m) (l : List ℕ) (b : Bool) :
    requests b (m::l) = requests true l := by
  simp [requests,ask,nextBit,active,nonsingle,h,show 2 ≤ m by omega,show m≠2 by omega]

theorem split_data (h : Skip w) :
    ∃ s, ShortRuns s ∧
      (∀ a b, sizes 1 (a++w++b) = sizes 1 a ++ s ++ sizes 1 b) ∧
      countRun w = s.length ∧ countHH w = requests true s ∧ w.length = s.sum+1 := by
  obtain ⟨s,e,g⟩ := h.sizes
  have u : sizes 1 w = 1::(s++[1]) := by simpa [sizes] using g [] []
  have d := size_count w 1
  have t := sum_sizes w 1
  simp only [u,List.length_cons,List.length_append,List.length_nil,List.sum_cons,
    List.sum_append,List.sum_nil] at d t
  refine ⟨s,e,g,by unfold countRun; omega,?_,by omega⟩
  rw [countHH,e.value]
  simp only [eq_self,true_and]
  cases s with
  | nil => simp at t d ⊢; omega
  | cons m s =>
    rw [List.length_cons] at d ⊢
    split_ifs <;> omega

end Parse

end Tiles

end HP3D.Profile.Runs
