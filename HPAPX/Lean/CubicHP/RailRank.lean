module

public import CubicHP.OverpassApart

/-! Ranks count strictly preceding rails in decreasing lexicographic
    order. This also breaks ties between tips of the same height. -/
@[expose] public section
namespace CubicHP.Build

namespace Exterior

def before (a b : Rail) := a.1 > b.1 ∨ a.1 = b.1 ∧ a.2 > b.2
instance (a b : Rail) : Decidable (before a b) := by unfold before; infer_instance

def rank (rs : List Rail) (r : Rail) : ℤ :=
  (rs.toFinset.filter (fun a => before a r)).card

variable {a b : Rail} {rs : List Rail}
theorem rank_bounds (rs : List Rail) (a : Rail) :
    0 ≤ rank rs a ∧ rank rs a ≤ rs.length := by
  have h := (Finset.card_filter_le rs.toFinset (fun b => before b a)).trans rs.toFinset_card_le
  unfold rank
  omega

theorem rank_lt (mem : a ∈ rs) (lt : before a b) : rank rs a < rank rs b := by
  unfold rank
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  refine Finset.ssubset_def.mpr ⟨?_,?_⟩
  · intro x mx
    obtain ⟨m,k⟩ := Finset.mem_filter.mp mx
    exact Finset.mem_filter.mpr ⟨m,by unfold before at *; omega⟩
  · intro sub
    have k := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr mem,lt⟩))).2
    exact (by simp [before] : ¬ before a a) k

theorem rank_ne (ma : a ∈ rs) (mb : b ∈ rs) (ne : a ≠ b) : rank rs a ≠ rank rs b := by
  have cmp : before a b ∨ before b a := by
    by_contra h
    unfold before at h
    exact ne (Prod.ext (by omega) (by omega))
  exact cmp.elim (fun t => (rank_lt ma t).ne) (fun t => (rank_lt mb t).ne.symm)

theorem ordered {r l : Arm} (s : r.right = l.right)
    (m : r.rail ∈ rs) (n : l.rail ∈ rs) (ne : r.rail ≠ l.rail)
    (base : ℤ) (dr : r.depth = base + rank rs r.rail)
    (dl : l.depth = base + rank rs l.rail) : r.Ordered l := by
  refine ⟨s,ne,?_,?_,?_⟩
  · have := rank_ne m n ne
    omega
  · intro h
    have := rank_lt n (b := r.rail) (.inl h)
    omega
  · intro h
    have := rank_lt m (b := l.rail) (.inl h)
    omega

end Exterior

end CubicHP.Build
