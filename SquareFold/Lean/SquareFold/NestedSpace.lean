module

public import SquareFold.NestedWalls

/-! Exact trimming conventions for a block of centers. A fully
cleared subgroup is an alternative lower bound in every interval. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)

def band (U : Finset ℤ) (a c : ℤ) (L R : Bool) :=
  span U (a+(if L then 4 else 1)) (c-(if R then 3 else 0))

def closedAt (U : Finset ℤ) (v : ℕ → ℤ) (n i : ℕ) :=
  if i < n then afterAt U v i else U.card + afterAt U v 0

def Space (x y : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (i j : ℕ) (L R : Bool) (k : ℕ) :=
  (if L then x i + 1 else y i) + k + (if R then 1 else 0) ≤ (if R then y j else x j) ∨
  k ≤ G i j

def Grant (U : Finset ℤ) (v : ℕ → ℤ) (n : ℕ) (G : ℕ → ℕ → ℕ) :=
  ∀ i j, i < j → j ≤ n → G i j ≤ (core U (v i) (v j)).card

variable {w : Word} {b : Board w} {U V : Finset ℤ} {n i j k : ℕ}
    {u a c x : ℤ} {v : ℕ → ℤ} {G : ℕ → ℕ → ℕ} {L R : Bool}

theorem core_band : core U a c ⊆ band U a c L R := by
  intro x m
  obtain ⟨h,l,r⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨h,by split <;> omega,by split <;> omega⟩

namespace Indexed
variable (p : Indexed b U V u n v)
include p

theorem unwrapped (g : Grant U v n G) (lt : i < j) (hi : j ≤ n)
    (ok : Space (loadAt U v) (afterAt U v) G i j L R k) :
    k ≤ (band U (v i) (v j) L R).card := by
  rcases ok with ok|h
  case inr => exact h.trans ((g _ _ lt hi).trans (Finset.card_le_card core_band))
  obtain ⟨e,f⟩ := p.inner_counts lt hi
  have h := p.gap lt.le hi
  have r : afterAt U v i + (span U (v i+1) (v j+1)).card = afterAt U v j :=
    span_count _ (by have := p.lt lt hi; omega)
  cases L <;> cases R <;>
    simp only [band,Bool.false_eq_true,ite_false,ite_true,sub_zero] at ok ⊢
  · omega
  · have := strip_right p.left (v i+1) (v j)
    omega
  · have := strip_left p.left (v i) (v j)
    omega
  have := strip_right p.left (v i+4) (v j)
  have := strip_left p.left (v i) (v j+1)
  omega

theorem available (g : Grant U v n G) (lt : i < j) (hi : j ≤ n)
    (ok : Space (loadAt U v) (closedAt U v n) G i j L R k) :
    k ≤ (band U (v i) (v j) L R).card := by
  have low := lt.trans_le hi
  simp only [Space,closedAt,ite_eq_left low] at ok
  rcases hi.eq_or_lt with rfl|h
  case inr =>
    rw [ite_eq_left h] at ok
    exact p.unwrapped g lt h.le ok
  rw [ite_eq_right (lt_irrefl j)] at ok
  have all : loadAt U v j ≤ afterAt U v j := count_le _ (by omega)
  have tot := p.total
  by_cases z : afterAt U v 0 = 0
  · apply p.unwrapped g lt le_rfl
    unfold Space
    split_ifs at * <;> omega
  have eq : front U (v 0+1) ⊆ {u} := by
    intro x m
    obtain ⟨q,e⟩ := Finset.mem_filter.mp m
    have := (p.sites x q).1
    rw [p.start] at e
    exact Finset.mem_singleton.mpr (by omega)
  have small : afterAt U v 0 ≤ 1 := (Finset.card_le_card eq).trans (by simp)
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < (front U (v 0+1)).card from Nat.pos_of_ne_zero z)
  have mx := (Finset.mem_filter.mp m).1
  have xu := Finset.mem_singleton.mp (eq m)
  have bound : Space (loadAt U v) (afterAt U v) G i j L false k := by
    unfold Space
    split_ifs at * <;> omega
  refine (p.unwrapped g lt le_rfl bound).trans (Finset.card_le_card ?_)
  intro y h
  obtain ⟨my,a,_⟩ := Finset.mem_filter.mp h
  have lo := p.lo lt.le
  have xy : x < y := by split at a <;> omega
  have := (p.left _ mx _ my xy).2
  rw [p.last]
  exact Finset.mem_filter.mpr ⟨my,a,by split <;> omega⟩

theorem band_bounds (hi : j ≤ n) (lt : i < j) (m : x ∈ band U (v i) (v j) L R) :
    v i+(if L then 4 else 2) ≤ x ∧ x+(if R then 4 else 2) ≤ v j ∧ (x-u)%2 = 0 := by
  obtain ⟨h,l,r⟩ := Finset.mem_filter.mp m
  have := p.parity_start (i := i) (by omega)
  have := p.parity_start hi
  have := p.center_even h (by omega)
  split_ifs at * <;> omega

theorem band_row (i j : ℕ) (L R : Bool) :
    Row b true (band U (v i) (v j) L R) :=
  p.toFrame.left_row (Finset.filter_subset _ _)

end Indexed
end SquareFold.Swing.Arcs
