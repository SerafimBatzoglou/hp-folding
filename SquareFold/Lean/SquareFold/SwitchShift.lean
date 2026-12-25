module

public import SquareFold.SwitchTotal

/-! Summing any local charge over the shifts of two rows visits
each ordered pair of slots exactly once, including repeated values. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

theorem tally_append (A B : List α) (f : α → ℤ) :
    tally (A++B) f = tally A f + tally B f := by
  simp only [tally,List.map_append,List.sum_append]

theorem tally_rotate (B : List β) (i : ℕ) (f : β → ℤ) : tally (B.rotate i) f = tally B f := by
  rw [List.rotate_eq_drop_append_take_mod,tally_append,add_comm,← tally_append,List.take_append_drop]

def atIndex (B : List β) (i : ℕ) (f : β → ℤ) := (B[i]?.map f).getD 0

theorem sweep (B : List β) {i : ℕ} (h : i < B.length) (f : β → ℤ) :
    tally (List.range B.length) (fun k => atIndex (B.rotate k) i f) = tally B f := by
  have e : (List.range B.length).map (fun k => atIndex (B.rotate k) i f) =
      (B.rotate i).map f := by
    refine List.ext_getElem (by simp) ?_
    intro k a b
    have l : k < B.length := by simpa using b
    rw [List.getElem_map,List.getElem_range,atIndex,List.getElem?_rotate h,Nat.add_comm i k,
      ← List.getElem?_rotate l,List.getElem?_eq_getElem (by simpa using l)]
    rw [List.getElem_map]
    rfl
  exact (congrArg List.sum e).trans (tally_rotate B i f)

def shift (A : List α) (B : List β) (f : α → β → ℤ) (k : ℕ) :=
  tally A.zipIdx fun x => atIndex (B.rotate k) x.2 (f x.1)

theorem shifts (A : List α) (B : List β) (f : α → β → ℤ)
    (h : A.length = B.length) :
    tally (List.range B.length) (shift A B f) = cross A B f := by
  unfold shift
  rw [tally_swap (List.range B.length) A.zipIdx (fun k x => atIndex (B.rotate k) x.2 (f x.1))]
  have p : tally A.zipIdx (fun x => tally (List.range B.length)
      (fun k => atIndex (B.rotate k) x.2 (f x.1))) =
      tally A.zipIdx ((fun x => tally B (f x)) ∘ Prod.fst) := by
    unfold tally
    congr 1
    apply List.map_congr_left
    intro x hx
    have := List.mem_zipIdx hx
    exact sweep B (by omega) _
  rw [p,tally,← List.map_map,List.zipIdx_map_fst]
  rfl

end SquareFold.Alignment
