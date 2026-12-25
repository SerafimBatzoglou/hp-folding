module

public import SquareHP.OriginalRanks

/-! Convert rank differences to longitudinal distances in the straight
    drawing. A group origin is its first rank on the center lane. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable (P : Plan) {l j a b : ℕ}

theorem axis_sum (l : ℕ) (h : a ≤ b) :
    P.axisX l b = P.axisX l a + ∑ i ∈ Finset.Ico a b, P.listStep l 2 i :=
  (Finset.sum_range_add_sum_Ico (P.listStep l 2) h).symm

def centerX (l j : ℕ) : ℤ := P.axisX l (P.startRank l j)

theorem center_advance (h : j+1 ≤ P.size.countF l) :
    P.centerX l (j+1) = P.centerX l j + P.flight l j := by
  unfold centerX
  rw [P.axis_sum l (P.start_strict l j).le,P.flight_sum h,Nat.cast_add]

theorem group_x (h : Program.Block l) (v : j < P.size.countF l)
    (lo : P.startRank l j ≤ a) (hi : a ≤ P.endRank l j) :
    P.axisX l a = P.axisX l (P.startRank l j) + (a-P.startRank l j)*118 := by
  have d (x) (u : x ∈ Finset.Ico (P.startRank l j) a) : P.listStep l 2 x = 118 := by
    obtain ⟨m,n⟩ := Finset.mem_Ico.mp u
    rw [← P.read h (by decide : 2 ≤ 4)]
    exact P.plain_center h v m (n.trans_le hi)
  rw [P.axis_sum l lo,Finset.sum_congr rfl d,Finset.sum_const,smul_eq_mul,Nat.card_Ico]

theorem active_ranks (l j : ℕ) : P.startRank l j ≤ P.backSlot l j ∧
    P.frontSlot l j < P.endRank l j :=
  ⟨P.place_lt l (show 29+33*j < 31+33*j by omega),
    P.place_lt l (show 33+33*j < 43+33*j by omega)⟩

theorem group_span (h : Program.Block l) (v : j < P.size.countF l)
    (lo : P.startRank l j ≤ a) (hi : a ≤ P.endRank l j) :
    P.centerX l j ≤ P.axisX l a ∧ (P.axisX l a:ℤ) ≤ P.centerX l j + P.size.ordinaryMass := by
  have n := (P.limits h v).2.2
  have := (P.size.bounds l).2
  rw [P.group_x h v lo hi]
  unfold centerX ordinaryMass
  omega

end SquareHP.Rails.Size.Plan
