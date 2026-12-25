module

public import SquareFold.BinCount

/-! Cancel the X sites preceding a Y with two neighbors. Such an X
is nonisolated and is never the last X before an isolated Y bin. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}

theorem other_lasts (d : Disjoint A B) (ne : (X rev A).Nonempty) :
    let p := matrix (X rev A) (Y rev B)
    ((lasts rev A B \ X rev (isolated A B)).card:ℤ) + population A B rev ≤
      A.card - ((isolated A B).card:ℤ) + (p.A+p.n) := by
  intro p
  let s := X rev A
  let t := Y rev B
  let I := X rev (isolated A B)
  let U := lasts rev A B \ I
  let R := (s \ I) \ U
  have cov : marks s t ⊆ (long s t ∪ longBoth s t) ∪ R.image (fun x => x+2) := by
    intro x m
    by_cases a : x-2 ∈ s
    · have out : x-2 ∉ I := by
        intro z
        have e := reflected.mp (Finset.mem_filter.mp m).2
        have := (sep_coord d z e).2.1
        omega
      have no : x-2 ∉ U := by
        intro z
        have b := (last_data d ne (Finset.mem_sdiff.mp z).1).2
        rw [show x-2+2=x by omega] at b
        exact b (Finset.mem_filter.mp m).1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x-2,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨a,out⟩,no⟩,by omega⟩)
    exact Finset.mem_union_left _ (long_first_iff.mpr ⟨m,a⟩)
  have := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le (long s t) (longBoth s t)
  have := Finset.card_image_le (s := R) (f := fun z => z+2)
  have sub : U ⊆ s \ I := by
    intro x i
    obtain ⟨m,k⟩ := Finset.mem_sdiff.mp i
    exact Finset.mem_sdiff.mpr ⟨(last_data d ne m).1,k⟩
  have e : R.card + U.card = (s \ I).card := Finset.card_sdiff_add_card_eq_card sub
  have f : (s \ I).card + I.card = s.card := Finset.card_sdiff_add_card_eq_card
    (Finset.image_mono _ (Finset.filter_subset _ _))
  have z : I.card = (isolated A B).card := X_card rev _
  have a : s.card = A.card := X_card rev _
  change (U.card:ℤ)+(marks s t).card ≤
    A.card - ((isolated A B).card:ℤ) + ((long s t).card+(longBoth s t).card:ℤ)
  omega

theorem bin_difference (d : Disjoint A B) (sides : Alignment.Sides A B)
    (mp : 0 < A.card) (eq : most A B = population A B rev) :
    let p := matrix (X rev A) (Y rev B)
    ((lengthsY rev A B).length:ℤ) ≤ (lengthsX rev A B).length+(p.A+p.n)+(p.B+p.m) := by
  intro p
  have ne : (X rev A).Nonempty := Finset.card_pos.mp (by rwa [X_card])
  obtain ⟨_,a,_⟩ := sides
  have y := y_bins d (evenSpace_X a rev)
  have x := x_bins d ne
  have u := other_lasts d ne
  have := Finset.card_sdiff_add_card_inter (lasts rev A B) (X rev (isolated A B))
  have v := (degree_one rev A B).1
  have k := total_most A B
  change p.B+p.m+(edges A B).card+(isolated A B).card = population A B rev + A.card at v
  dsimp only at u
  unfold p at *
  omega

end SquareFold.Units.Arc
