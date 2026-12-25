module

public import SquareHP.GroupSpan

/-! The origin is read directly from the input index. The central run
    from that site through the last rank of the group has length at most D. -/
@[expose] public section
namespace SquareHP

theorem Travel.distance {a b : Site} {n : ℕ} {S : Finset Site} (p : Travel a b n S) :
    Box.dist a b ≤ n := by
  induction p with
  | here => simp [Box.dist]
  | step e =>
    have := unit_cases e
    unfold Box.dist
    omega
  | join _ _ x y =>
    unfold Box.dist at *
    omega

theorem Fold.time_distance {w : Word} (f : Fold w) {i j : ℕ} (le : i ≤ j) (len : j < w.length) :
    Box.dist (f.atTime i) (f.atTime j) ≤ ((j-i : ℕ) : ℤ) :=
  (Travel.chain f.atTime i j le (fun t _ b => f.step_time (by omega : t+1 < w.length))).distance

namespace Rails.Size.Plan
variable (P : Plan) (f : Fold P.word) {l j : ℕ}

def centralTime (l a : ℕ) := P.program.schedule.time ((l+2)/2) a
def originTime (l j : ℕ) := P.centralTime l (P.startRank l j)
def origin (l j : ℕ) := f.atTime (P.originTime l j)

theorem center_arm (h : Program.Block l) :
    (l+2)/2 < 11 ∧ row ((l+2)/2) = l+2 := by
  rcases h with rfl|rfl|rfl <;> decide

theorem center_time (h : Program.Block l) {x : HPos P.word}
    (line : P.program.lineNo x = l+2) :
    x.val.val = P.centralTime l (P.program.loc x) := by
  obtain ⟨p,q⟩ := center_arm h
  have eq : (P.program.arm x).val = (l+2)/2 :=
    row_inj (P.program.arm x).isLt (by omega) (line.trans q.symm)
  rw [P.program.time_of x,eq]
  rfl

theorem central_valid (h : Program.Block l) {k : ℕ} (b : k < P.size.width l) :
    P.centralTime l k < P.word.length := by
  obtain ⟨u,v⟩ := center_arm h
  have n : k < P.size.width (row ((l+2)/2)) := by
    rwa [v,h.width P.size _ (by omega) (by omega)]
  let M : Mark P.size := ⟨⟨(l+2)/2,by omega⟩,⟨k,n⟩⟩
  change P.program.schedule.time M.arm.val M.loc.val < P.word.length
  rw [← P.program.schedule.read_time M]
  exact (M.site P.program.schedule.tape).val.isLt

theorem central_elapsed (h : Program.Block l) {a b : ℕ} (le : a ≤ b) (len : b < P.size.width l) :
    P.centralTime l b = P.centralTime l a +
      ∑ x ∈ Finset.Ico a b, P.program.intra (l+2) x := by
  obtain ⟨u,v⟩ := center_arm h
  have n : a+(b-a) < P.size.width (row ((l+2)/2)) := by
    rwa [Nat.add_sub_of_le le,v,h.width P.size _ (by omega) (by omega)]
  have e := P.program.schedule.interval (by omega : (l+2)/2 < 21) n
  dsimp only at e
  rw [ite_eq_left u,Nat.add_sub_of_le le,v] at e
  rw [Finset.sum_Ico_eq_sum_range]
  exact e

theorem offset (h : Program.Block l) (hj : j < P.size.countF l)
    {a : ℕ} (u : P.startRank l j ≤ a) (v : a ≤ P.endRank l j) :
    P.centralTime l a = P.originTime l j + (a-P.startRank l j)*118 := by
  have b := (P.limits h hj).2.2
  have len : a < P.size.width l := by omega
  rw [P.central_elapsed h u len]
  have eq (x) (m : x ∈ Finset.Ico (P.startRank l j) a) :
      P.program.intra (l+2) x = 118 :=
    P.plain_center h hj (Finset.mem_Ico.mp m).1 ((Finset.mem_Ico.mp m).2.trans_le v)
  rw [Finset.sum_congr rfl eq,Finset.sum_const,smul_eq_mul,Nat.card_Ico]
  rfl

theorem short_run (h : Program.Block l) (hj : j < P.size.countF l) {x : HPos P.word}
    (line : P.program.lineNo x = l+2)
    (u : P.startRank l j ≤ P.program.loc x) (v : P.program.loc x ≤ P.endRank l j) :
    P.originTime l j ≤ x.val.val ∧ (x.val.val : ℤ) ≤ P.originTime l j + P.size.ordinaryMass := by
  have := (P.limits h hj).2.2
  have := (P.size.bounds l).2
  rw [P.center_time h line,P.offset h hj u v]
  unfold ordinaryMass
  omega

end Rails.Size.Plan
end SquareHP
