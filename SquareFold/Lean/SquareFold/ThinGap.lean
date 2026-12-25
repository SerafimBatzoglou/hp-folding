module

public import SquareFold.KeepUnits

/-! Keep any subset of the opposite representatives. The cut can
still start at the old gap boundary even if its owner was removed. -/
@[expose] public section
namespace SquareFold.Cuts
open SquareFold.Units

variable {A B R : Finset ℤ} {u : ℤ}

theorem rank_at {x y : ℤ} (m : x ∈ A ∪ B) :
    rank A B x < rank A B y ↔ x < y := by
  refine ⟨fun lt => ?_,rank_lt m⟩
  by_contra! bad
  have := mono A bad
  have := mono B bad
  unfold rank at lt
  omega

theorem split_right_sub (ne : A.Nonempty) (sub : A ⊆ R) (dis : Disjoint R B)
    (hu : u ∈ R) (o : ∀ y ∈ B, predecessor R y = u) : Split A B := by
  apply split_of_order (c := rank A B (u+1)) ne
  intro x hx y hy
  have a := Finset.mem_union_left B hx
  have b := Finset.mem_union_right A hy
  rw [earlier b a]
  have r := gap_order hu (sub hx) (o y hy)
    (fun e => Finset.disjoint_left.mp dis (sub hx) (e ▸ hy))
    (fun e => Finset.disjoint_left.mp dis hu (e ▸ hy))
  have := rank_at (y := u+1) a
  have := rank_at (y := u+1) b
  omega

theorem split_left_sub (ne : A.Nonempty) (sub : B ⊆ reflect (-1) R)
    (dis : Disjoint A (reflect (-1) R))
    (hu : u ∈ R) (o : ∀ x ∈ A, predecessor R (-1-x) = u) : Split A B := by
  apply split_of_order (c := rank A B (-1-u)) ne
  intro x hx y hy
  have a := Finset.mem_union_left B hx
  have b := Finset.mem_union_right A hy
  rw [earlier b a]
  have r := gap_order hu (reflected.mp (sub hy)) (o x hx)
    (fun e => Finset.disjoint_left.mp dis hx ((show y=x by omega) ▸ sub hy))
    (fun e => Finset.disjoint_left.mp dis hx (reflected.mpr (e.symm ▸ hu)))
  have := rank_at (y := -1-u) a
  have := rank_at (y := -1-u) b
  omega

end SquareFold.Cuts
