module

public import SquareHP.StraightPiece

/-! Recover the direction by two coordinate comparisons on the first
    two origins. This does not require computing the four corner paths. -/
@[expose] public section
namespace SquareHP

def readAxis (p q : Site) : Site :=
  if max (q.1-p.1) (p.1-q.1) ≥ max (q.2-p.2) (p.2-q.2)
  then if p.1 ≤ q.1 then (1,0) else (-1,0)
  else if p.2 ≤ q.2 then (0,1) else (0,-1)

theorem readAxis_correct {p q v : Site} {n d : ℤ} (u : v ∈ dirs) (sep : 2*d < n)
    (close : supDist q (shift p v n) ≤ d) : readAxis p q = v := by
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  rcases u with rfl|rfl|rfl|rfl <;>
    simp [shift,supDist,readAxis] at close ⊢ <;> split_ifs <;> first | rfl | omega

namespace Rails.Size.Plan
variable (P : Plan) (f : Fold P.word)

def axisAt (j : ℕ) := readAxis (P.origin f 10 j) (P.origin f 10 (j+1))

theorem axisAt_eq (S : P.Scaled) {j : ℕ} (hj : j < P.size.groups)
    (m : P.internal j) {v : Site} (g : P.Directed f j v) : P.axisAt f j = v := by
  apply readAxis_correct (show v ∈ dirs from Bearing.unit g) _ (g.error S m)
  have h : Program.Block 10 := .inr (.inl rfl)
  have := (S.radius h (j := j) hj).1
  have := P.drift_limit
  unfold spanZ
  omega

theorem read_piece (S : P.Scaled) {l r : ℕ} (lt : l < r) (len : r < P.size.groups)
    (m : P.internal l) (G : P.StraightPiece f l r) :
    P.axisAt f l ∈ dirs ∧ ∀ j k, l ≤ j → j ≤ k → k ≤ r →
      supDist (P.origin f 10 k) (shift (P.origin f 10 j) (P.axisAt f l) (P.nominal j k)) ≤
        ((k:ℤ)-j)*P.drift := by
  obtain ⟨v,u,t,e⟩ := G
  rw [P.axisAt_eq f S (lt.trans len) m (t l le_rfl lt)]
  exact ⟨u,e⟩

end Rails.Size.Plan
end SquareHP
