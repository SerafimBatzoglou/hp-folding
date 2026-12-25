module

public import SquareFold.MixedRepresent
public import SquareFold.MixedBounds

/-! Transfer the one and two interval estimates to physical groups.
Only the omitted references are charged for missing sites, once
across both groups. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing Swing.Arcs
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u W : ℤ}
    {a n k L : ℕ}

theorem rank_bound {V : Finset ℤ} (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (T : V ⊆ tokens rev B) (nv : V.card = n)
    (small : (V ∩ singles rev B).card ≤ n-(mids rev B).card)
    (stop : Stop n a k L) (h : u ∈ armA rev A) :
    (reps V (X rev (partY rev A B u))).card ≤ L ∧
    ∀ z ∈ armA rev A, u ≠ z → GapGrid n a k L →
      (reps V (X rev (partY rev A B u))).card +
        (reps V (X rev (partY rev A B z))).card ≤ L := by
  have num := e.centers
  have more := e.space
  have pos := e.pos
  obtain ⟨U,C,nu⟩ := Finset.exists_subset_card_eq
    (show a ≤ (X rev (centers A)).card by rw [X_card,center_card]; exact num)
  have hp : 4 ≤ Sites.period w := by unfold Sites.period; omega
  have vt : Tight (Sites.period w) V := fun _ i _ j => tight_tokens s rev _ (T i) _ (T j)
  obtain ⟨x,p⟩ := listing (U := U) (fun _ i _ j => tight_centers s rev _ (C i) _ (C j)) hp (by omega)
  obtain ⟨v,q⟩ := listing vt hp (by omega)
  let R := build_rows s l r C T p q (q.toLine.cut u)
  have cost : 2*W+((V ∩ singles rev B).card:ℤ) ≤ 4*(k:ℤ) := by
    have := e.charge
    have := mid_count rev B
    omega
  have cu := within_centers C
  have vu := within_tokens T
  have loc {z} (i : z ∈ armA rev A) : start w rev ≤ z ∧ z < start w rev+Sites.period w :=
    ⟨(inside (head_mem i)).1.le,(inside (head_mem i)).2⟩
  let group := fun z => (reps V (X rev (partY rev A B z))).image (lift (Sites.period w) u)
  have size (z) : (group z).card = (reps V (X rev (partY rev A B z))).card :=
    lift_card vt (by omega) reps_sub u
  have block {z} (i : z ∈ armA rev A) : Block x (q.view u) V.card (group z) := by
    intro ne
    obtain ⟨_,left,_⟩ := s
    exact p.span q (cu.fits (loc h)) (vu.fits (loc h)) reps_sub (Finset.image_nonempty.mp ne)
      (vacant cu vu (Arc.actual_gap d i) (evenSpace_X left rev)
        (C.trans (Finset.image_mono _ (center_sub A))) h)
  constructor
  · have bound := R.one_group low e.short cost (z := L) (by rw [nv,nu]; exact stop) (block h)
    rwa [size] at bound
  intro z i ne grid
  have ord := ordered vu (Arc.actual_gap d h) (Arc.actual_gap d i) ne (loc i)
  have bound := R.two_groups low e.short cost (z := L) (by rw [nv,nu]; exact grid)
    (block h) (block i) ord
  rwa [size,size] at bound

theorem group_bound (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (stop : Stop n a k L) (h : u ∈ armA rev A) :
    outY rev A B u ≤ 2*(L+(units B-n)) ∧
    ∀ z ∈ armA rev A, u ≠ z → GapGrid n a k L →
      outY rev A B u + outY rev A B z ≤ 2*(L+(units B-n)) := by
  obtain ⟨V,T,nv,small⟩ := prefer e.tokens rev
  obtain ⟨one,two⟩ := rank_bound s d l r low e T nv small stop h
  constructor
  · have := count_one (A := A) T u
    omega
  intro z i ne grid
  have := two z i ne grid
  have := count_two (A := A) T ne
  omega

theorem sum_one_two {xs : List ℕ} {c : ℕ} (len : xs.length ≤ 2)
    (one : ∀ j ∈ xs, j ≤ c)
    (two : xs.length = 2 → xs.Pairwise (fun x y => x+y ≤ c)) : xs.sum ≤ c := by
  rcases xs with _ | ⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩
  · exact Nat.zero_le _
  · simpa using one x (by simp)
  · simpa using two rfl
  simp at len

theorem population (s : Sides A B) (d : Disjoint A B) (l : A ⊆ D) (r : B ⊆ D)
    (low : Low (Sites.board rev D) W) (e : Enough A B W n a k L)
    (stop : Stop n a k L) (len : (lengthsY rev A B).length ≤ 2)
    (pair : (lengthsY rev A B).length = 2 → GapGrid n a k L) :
    (lengthsY rev A B).sum ≤ 2*(L+(units B-n)) := by
  apply sum_one_two len
  · intro j i
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp i
    rw [Finset.mem_sort] at m
    exact (group_bound s d l r low e stop (Finset.mem_filter.mp m).1).1
  intro eq
  rw [lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro x i y j ne
  rw [Finset.mem_sort] at i j
  exact (group_bound s d l r low e stop (Finset.mem_filter.mp i).1).2
    y (Finset.mem_filter.mp j).1 ne (pair eq)

end SquareFold.Mixed
