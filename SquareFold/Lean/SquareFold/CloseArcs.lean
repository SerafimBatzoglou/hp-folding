module

public import SquareFold.CloseBunch
public import SquareFold.CloseNested

/-! Lift the first midpoint to the end, so the midpoint block
following slot i through slot j has exactly j−i members. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C T : Finset ℤ} {n h i j : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

structure Placed (b : Board w) (U V A : Finset ℤ) (v : ℕ → ℤ) (i : ℕ) : Prop where
  sub : A ⊆ U
  clear : Clear b.n A V
  slot : ∀ x ∈ A, v i < x ∧ x < v (i+1)

theorem Placed.merge (r : Placed b U V A v i) (s : Placed b U V B v i) :
    Placed b U V (A ∪ B) v i := by
  refine ⟨Finset.union_subset r.sub s.sub,fun x m => ?_,fun x m => ?_⟩
  · exact (Finset.mem_union.mp m).elim (r.clear x) (s.clear x)
  exact (Finset.mem_union.mp m).elim (r.slot x) (s.slot x)

def stretch (b : Board w) (V : Finset ℤ) (u : ℤ) (v : ℕ → ℤ) (i j : ℕ) :=
  span (turn b V (u+1)) (v i+1) (v j+1)

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem count_up (hi : i ≤ n) (pos : 0 < n) : count (turn b V (u+1)) (v i+1) = i := by
  have succ (k : ℕ) (hk : k < n) : count V (v k+1) = k+1 := by
    have eq : front V (v k+1) = insert (v k) (front V (v k)) := by
      ext x
      simp only [front,Finset.mem_filter,Finset.mem_insert]
      by_cases e : x = v k
      · subst x; exact iff_of_true ⟨p.mem _ hk,by omega⟩ (.inl rfl)
      simp only [e,false_or,and_congr_right_iff]
      intro _
      omega
    rw [count,eq,Finset.card_insert_of_notMem (by simp [front])]
    exact congrArg (·+1) (p.rank k hk.le)
  have start := succ 0 pos
  rw [p.start] at start
  rcases hi.eq_or_lt with eq|lt
  · rw [eq,p.last,add_right_comm]
    have e := count_wrap p.right p.tokens (a := u+1) (c := u+1) (by omega) le_rfl
    rw [p.size] at e
    omega
  have := p.tokens _ (p.mem _ lt)
  have e := count_turn (b := b) p.tokens (a := u+1) (c := v i+1) (by omega) (by omega)
  rw [succ i lt] at e
  omega

theorem stretch_size (le : i ≤ j) (hi : j ≤ n) (pos : 0 < n) :
    (stretch b V u v i j).card = j-i := by
  have h : count (turn b V (u+1)) (v i+1) + (stretch b V u v i j).card =
      count (turn b V (u+1)) (v j+1) :=
    span_count _ (by have := p.le le hi; omega)
  rw [p.count_up (le.trans hi) pos,p.count_up hi pos] at h
  omega

theorem placed_turn (r : Placed b U V A v i) (hi : i < n) :
    turn b A (u+1) = A :=
  fixed b (fun x m => (p.lo hi.le).trans_lt (r.slot x m).1)

theorem placed_before (r : Placed b U V A v i) (hi : i < n) :
    Before A (stretch b V u v i j) := by
  intro x m y l
  have e : y ∈ turn b V (u+1) := (Finset.mem_filter.mp l).1
  have left := (Finset.mem_filter.mp l).2.1
  have := r.slot _ m
  suffices v (i+1) ≤ y by omega
  obtain ⟨z,k,rfl⟩ := Finset.mem_image.mp e
  have := p.tokens _ k
  have := p.hi (i := i+1) (by omega)
  unfold roll at *
  split_ifs at * <;> try omega
  by_contra! bad
  have a := count_lt k bad
  have y0 := count_lt (p.mem _ hi) (show v i < z by omega)
  rw [p.rank _ (by omega)] at a
  rw [p.rank _ hi.le] at y0
  omega

omit p in
theorem before_placed (r : Placed b U V A v j) :
    Before (stretch b V u v i j) A := by
  intro x m y l
  have := (Finset.mem_filter.mp m).2.2
  have := r.slot _ l
  omega

theorem placed_tight (s : A ⊆ U) (h : Clear b.n A V) (fix : turn b A (u+1) = A) :
    Tight b.n (A ∪ turn b V (u+1)) := by
  have c := h.roll_at (b := b) (u+1)
  rw [fix] at c
  exact c.tight (fun _ m _ k => p.left _ (s m) _ (s k)) (p.right.rolled _ b.even)

theorem group_stretch (s : turn b V (u+1) ⊆ T) (i j : ℕ) :
    Group b T false (stretch b V u v i j) :=
  ⟨(show stretch b V u v i j ⊆ turn b V (u+1) from Finset.filter_subset _ _).trans s,
    fun _ m => (p.partner.rolled (u+1)).2 _ (Finset.mem_filter.mp m).1⟩

theorem group_placed (r : Placed b U V A v i) (s : A ⊆ T) :
    Group b T true A := ⟨s,fun _ m => p.center.2 _ (r.sub m)⟩

end Indexed
end SquareFold.Swing.Arcs
