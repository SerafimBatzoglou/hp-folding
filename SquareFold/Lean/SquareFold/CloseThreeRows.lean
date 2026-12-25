module

public import SquareFold.CloseArcs

/-! Consequences of low score for two or three distinct slots.
Every arc length is obtained from the same cyclic indexing. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C : Finset ℤ} {n i j H : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

structure TestThree (H x y z l m r : ℕ) : Prop where
  xy : TestPair H x y l (m+r)
  yz : TestPair H y z m (r+l)
  zx : TestPair H z x r (l+m)
  first : min x r + min l z + min y m ≤ H
  second : min l x + min y r + min m z ≤ H
  third : min y l + min m x + min z r ≤ H

theorem three_test {T D E F : Finset ℤ} (z : Low b H) (s : Six b true T A B C D E F) :
    TestThree H A.card C.card E.card B.card D.card F.card := by
  refine ⟨s.first_two z,?_,?_,s.nested z,?_,?_⟩
  · simpa only [shift_card] using s.rotate.rotate.first_two z
  · simpa only [shift_card] using s.rotate.rotate.rotate.rotate.first_two z
  · simpa only [shift_card] using s.rotate.nested z
  simpa only [shift_card] using s.rotate.rotate.nested z

theorem Clear.join {N : ℤ} (l : Clear N A V) (r : Clear N B V) : Clear N (A ∪ B) V :=
  fun x m => (Finset.mem_union.mp m).elim (l x) (r x)

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem two_test (z : Low b H) (a : Placed b U V A v 0) (c : Placed b U V C v i)
    (lo : 0 < i) (hi : i < n) : TestPair H A.card C.card i (n-i) := by
  let T := A ∪ C ∪ turn b V (u+1)
  have fix : turn b (A ∪ C) (u+1) = A ∪ C := by
    rw [turn,Finset.image_union]
    exact congrArg₂ (· ∪ ·) (p.placed_turn a (lo.trans hi)) (p.placed_turn c hi)
  have t : Tight b.n T := p.placed_tight (Finset.union_subset a.sub c.sub) (a.clear.join c.clear) fix
  have ab := p.placed_before (j := i) a (lo.trans hi)
  have bc := before_placed (b := b) (u := u) (i := 0) c
  have cd := p.placed_before (j := n) c hi
  have hb : (stretch b V u v 0 i).Nonempty :=
    Finset.card_pos.mp (by rw [p.stretch_size lo.le hi.le (by omega)]; omega)
  have ac := ab.via bc hb
  have bd : Before (stretch b V u v 0 i) (stretch b V u v i n) := by
    intro x m y k
    exact (Finset.mem_filter.mp m).2.2.trans_le (Finset.mem_filter.mp k).2.1
  have h : Four b true T A (stretch b V u v 0 i) C (stretch b V u v i n) :=
    ⟨t,p.group_placed a (by unfold T; exact Finset.subset_union_left.trans Finset.subset_union_left),
     p.group_stretch Finset.subset_union_right _ _,
     p.group_placed c (by unfold T; exact Finset.subset_union_right.trans Finset.subset_union_left),
     p.group_stretch Finset.subset_union_right _ _,ab,ac,ab.via bd hb,bc,bd,cd⟩
  simpa only [shift_card,p.stretch_size lo.le hi.le (lo.trans hi),
    p.stretch_size hi.le le_rfl (lo.trans hi),Nat.sub_zero] using
      (Limited.six z.limited h.rotate).flip

theorem three_slots (z : Low b H) (a : Placed b U V A v 0)
    (c : Placed b U V B v i) (e : Placed b U V C v j)
    (lo : 0 < i) (mid : i < j) (hi : j < n)
    (ha : A.Nonempty) (hc : B.Nonempty) (he : C.Nonempty) :
    TestThree H A.card B.card C.card i (j-i) (n-j) := by
  have pos := lo.trans (mid.trans hi)
  let T := A ∪ B ∪ C ∪ turn b V (u+1)
  have fix : turn b (A ∪ B ∪ C) (u+1) = A ∪ B ∪ C := by
    rw [turn,Finset.image_union,Finset.image_union]
    exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (p.placed_turn a pos)
      (p.placed_turn c (mid.trans hi))) (p.placed_turn e hi)
  have t : Tight b.n T := p.placed_tight (Finset.union_subset (Finset.union_subset a.sub c.sub)
    e.sub) ((a.clear.join c.clear).join e.clear) fix
  have hb := p.stretch_size lo.le (mid.trans hi).le pos
  have hd := p.stretch_size mid.le hi.le pos
  have hf := p.stretch_size hi.le le_rfl pos
  have h : Six b true T A (stretch b V u v 0 i) B (stretch b V u v i j) C (stretch b V u v j n) :=
    ⟨t,p.group_placed a (by unfold T; exact (Finset.subset_union_left.trans
        Finset.subset_union_left).trans Finset.subset_union_left),
     p.group_stretch Finset.subset_union_right _ _,
     p.group_placed c (by unfold T; exact (Finset.subset_union_right.trans
        Finset.subset_union_left).trans Finset.subset_union_left),
     p.group_stretch Finset.subset_union_right _ _,
     p.group_placed e (by unfold T; exact Finset.subset_union_right.trans Finset.subset_union_left),
     p.group_stretch Finset.subset_union_right _ _,
     p.placed_before a pos,before_placed c,p.placed_before c (mid.trans hi),
     before_placed e,p.placed_before e hi,ha,Finset.card_pos.mp (by omega),hc,
     Finset.card_pos.mp (by omega),he,Finset.card_pos.mp (by omega)⟩
  simpa only [hb,hd,hf,Nat.sub_zero] using three_test z h

theorem filled (hi : i < n) :
    Placed b U V (core U (v i) (v (i+1))) v i ∧
    afterAt U v (i+1) ≤ loadAt U v i + (core U (v i) (v (i+1))).card+2 := by
  refine ⟨⟨Finset.filter_subset _ _,?_,?_⟩,?_⟩
  · apply core_clear p.tokens p.parity (p.lo hi.le) (p.hi (by omega)) _ (Finset.Subset.refl _)
    intro y m
    by_contra! bad
    have a := count_lt (p.mem _ hi) bad.1
    have c := count_lt m bad.2
    rw [p.rank _ hi.le] at a
    rw [p.rank _ (by omega)] at c
    omega
  · intro x m
    have := (Finset.mem_filter.mp m).2
    omega
  have := (p.inner_counts (i := i) (j := i+1) (by omega) (by omega)).1
  have := strip_both p.left (v i) (v (i+1))
  omega

end Indexed
end SquareFold.Swing.Arcs
