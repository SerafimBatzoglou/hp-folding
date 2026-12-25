module

public import SquareFold.OverlapCredit
public import SquareFold.Isolation

/-! In the two signed coordinates a backbone edge has sum zero
or minus two. Count the union of incident sites, keeping a lower
bound for the intersection instead of discarding it. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def otherMarks (s t : Finset ℤ) := s.filter fun x => -x-2 ∈ t

theorem other_symm (s t : Finset ℤ) : (otherMarks s t).card = (otherMarks t s).card := by
  apply Finset.card_bij (fun x _ => -x-2)
  · intro x h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨b,by rwa [show -(-x-2)-2=x by omega]⟩
  · intros; omega
  intro x h
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  exact ⟨-x-2,Finset.mem_filter.mpr ⟨b,by rwa [show -(-x-2)-2=x by omega]⟩,by omega⟩

theorem twice_marked (s t : Finset ℤ) :
    (both t s).card+(short t s).card+(alone t s).card ≤
      (marks s t ∩ otherMarks s t).card := by
  have a : Disjoint (seconds t s) (short t s) := by
    rw [Finset.disjoint_left]
    intro x i j
    have m := (Finset.mem_filter.mp (Finset.mem_filter.mp j).1).1
    exact (Finset.mem_filter.mp m).2 (Finset.mem_filter.mp i).2
  rw [add_right_comm,← seconds_count,← Finset.card_union_of_disjoint a]
  apply Finset.card_le_card_of_injOn (fun x => -x)
  · intro x i
    have b : x ∈ marks t s ∧ x-2 ∈ t := by
      rcases Finset.mem_union.mp i with m|m
      · exact ⟨(Finset.mem_filter.mp m).1,start (Finset.mem_filter.mp m).2⟩
      obtain ⟨f,p⟩ := Finset.mem_filter.mp m
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp f).1).1,p⟩
    obtain ⟨t,s⟩ := Finset.mem_filter.mp b.1
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨s,by simpa using t⟩,
      Finset.mem_filter.mpr ⟨s,by simpa using b.2⟩⟩
  intro x _ y _ e
  exact neg_injective e

variable {w : Word}

theorem other_eq (rev : Bool) (s t : Finset (Idx w)) :
    (otherMarks (X rev s) (Y rev t)).card = (directedPairs (!rev) s t).card := by
  have e : otherMarks (X rev s) (Y rev t) = reflect 0 (marks (X (!rev) s) (Y (!rev) t)) := by
    ext x
    cases rev <;>
      simp only [otherMarks,marks,Finset.mem_filter,Y,reflected,X,Finset.mem_image,coord,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;>
      apply and_congr <;> apply exists_congr <;> intro i <;> apply and_congr_right <;> intro <;> omega
  rw [e,reflect_card,directed_eq]

theorem all_marks (rev : Bool) (s t : Finset (Idx w)) :
    (marks (X rev s) (Y rev t)).card + (otherMarks (X rev s) (Y rev t)).card =
      (edges s t).card := by
  rw [other_eq,← directed_eq,← edge_count]
  cases rev
  · rfl
  exact Nat.add_comm _ _

end SquareFold.Units
