module

public import SquareFold.CloseFirst

/-! Reindex both prefix counts around any midpoint. A site equal to the
new origin belongs to the new first closed prefix, never to its open one. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V S : Finset ℤ} {n h i : ℕ}
  {u a c : ℤ} {v : ℕ → ℤ}

theorem count_turn (sites : ∀ x ∈ S, u ≤ x ∧ x < u+b.n)
    (ct : a ≤ c) (hi : c ≤ u+b.n) :
    count (turn b S a) c + count S a = count S c := by
  have eq : front (turn b S a) c = span S a c := by
    ext x
    simp only [turn,front,span,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,i,rfl⟩,small⟩
      have := sites y i
      unfold roll at *
      split_ifs at * <;> first | omega | exact ⟨i,by omega,by omega⟩
    rintro ⟨i,j,k⟩
    exact ⟨⟨x,i,by simp [roll,j.not_gt]⟩,k⟩
  rw [count,eq,add_comm]
  exact span_count _ ct

theorem count_wrap (q : Tight b.n S) (sites : ∀ x ∈ S, u ≤ x ∧ x < u+b.n)
    (base : u ≤ c) (ct : c ≤ a) :
    count (turn b S a) (c+b.n) + count S a = count S c + S.card := by
  let P := back S a ∪ front S c
  have sub : P ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have dis : Disjoint (back S a) (front S c) := by
    rw [Finset.disjoint_left]
    intro x i j
    have := (Finset.mem_filter.mp i).2
    have := (Finset.mem_filter.mp j).2
    omega
  have eq : front (turn b S a) (c+b.n) = turn b P a := by
    ext x
    constructor
    · intro i
      obtain ⟨m,k⟩ := Finset.mem_filter.mp i
      obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp m
      refine Finset.mem_image.mpr ⟨y,?_,rfl⟩
      simp only [P,back,front,Finset.mem_union,Finset.mem_filter,j,true_and]
      unfold roll at k
      split at k <;> omega
    intro i
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,sub j,rfl⟩,?_⟩
    have := sites y (sub j)
    simp only [P,back,front,Finset.mem_union,Finset.mem_filter] at j
    unfold roll
    split <;> omega
  have e : (turn b P a).card = P.card := q.roll_card b.pos sub _
  unfold count
  rw [eq,e,show P = back S a ∪ front S c from rfl,Finset.card_union_of_disjoint dis]
  have := split_card S a
  omega

def lap (n mass : ℕ) (x : ℕ → ℕ) (i : ℕ) := if i < n then x i else x (i-n)+mass

def pivot (b : Board w) (v : ℕ → ℤ) (n h i : ℕ) :=
  if h+i < n then v (h+i) else v (h+i-n)+b.n

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem turn_count (q : Tight b.n S) (sites : ∀ x ∈ S, u ≤ x ∧ x < u+b.n)
    (hh : h < n) {d : ℤ} (lo : 0 ≤ d) (hi : d ≤ 1) (hi' : i < n ∨ i = n ∧ d = 0) :
    count (turn b S (v h)) (pivot b v n h i+d) + count S (v h) =
      lap n S.card (fun k => count S (v k+d)) (h+i) := by
  unfold pivot lap
  have a := p.tokens _ (p.mem h hh)
  split
  · rename_i small
    have := p.tokens _ (p.mem _ small)
    have := p.le (i := h) (j := h+i) (by omega) small.le
    exact count_turn (b := b) sites (by omega) (by omega)
  rename_i big
  have k : h+i-n ≤ h := by omega
  have c := p.lo (i := h+i-n) (by omega)
  have le : v (h+i-n)+d ≤ v h := by
    rcases k.eq_or_lt with e|e
    · rw [e]; omega
    have := p.lt e hh.le
    omega
  rw [add_right_comm]
  exact count_wrap q sites (by omega) le

theorem pivoted (hh : h < n) :
    Indexed b (turn b U (v h)) (turn b V (v h)) (v h) n (pivot b v n h) := by
  have a := p.tokens _ (p.mem h hh)
  refine ⟨p.toFrame.rot a.1 a.2,(p.right.roll_card b.pos (Finset.Subset.refl _) _).trans p.size,?_,?_,?_,?_⟩
  · simp [pivot,hh]
  · simp [pivot]
  · intro i hi
    unfold pivot
    split
    · rename_i small
      have := p.le (i := h) (j := h+i) (by omega) small.le
      exact Finset.mem_image.mpr ⟨_,p.mem _ small,by simp [roll,this.not_gt]⟩
    have e := p.lt (i := h+i-n) (by omega) hh.le
    exact Finset.mem_image.mpr ⟨_,p.mem (h+i-n) (by omega),by simp [roll,e]⟩
  intro i hi
  have z := p.turn_count p.right p.tokens hh (d := 0) le_rfl (by decide)
    (i := i) (by omega)
  simp only [add_zero,p.rank h hh.le,p.size,lap] at z
  split at z
  · rw [p.rank _ (by omega)] at z
    omega
  rw [p.rank _ (by omega)] at z
  omega

end Indexed
end SquareFold.Swing.Arcs
