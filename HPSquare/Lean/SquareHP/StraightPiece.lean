module

public import SquareHP.PieceAxis

/-! One exceptional set for the whole mobile list. Outside it, a
    contiguous piece with internal movements can be straightened with
    a uniform displacement bound over every subinterval. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
variable {P : Plan} {f : Fold P.word} {j k : ℕ} {v : Site}

theorem Directed.error (g : P.Directed f j v) (S : P.Scaled) (m : P.internal j) :
    supDist (P.origin f 10 (j+1)) (shift (P.origin f 10 j) v (P.spanZ j)) ≤ P.drift := by
  apply Bearing.error g
  · rw [P.mobile_time m]
    unfold spanZ
    omega
  apply (Int.le_ediv_iff_mul_le (show 0 < P.size.K by have := P.size.large_K; omega)).mpr
  rw [mul_comm,spanZ,← sub_sub]
  have := S.flight_margin m
  omega

theorem accumulating (S : P.Scaled) (le : j ≤ k)
    (run : ∀ i, j ≤ i → i < k → P.Directed f i v ∧ P.internal i) :
    supDist (P.origin f 10 k) (shift (P.origin f 10 j) v (P.nominal j k)) ≤
      ((k:ℤ)-j)*P.drift := by
  induction k, le using Nat.le_induction with
  | base => simp [nominal,supDist,shift]
  | succ k le ih =>
    have a := ih (fun i u w => run i u (by omega))
    obtain ⟨d,m⟩ := run k le (by omega)
    have e := shift_error a (d.error S m)
    rw [nominal,Finset.sum_Ico_succ_top le,Nat.cast_succ,
      show (k:ℤ)+1-j = (k:ℤ)-j+1 by omega,add_mul,one_mul]
    exact e

def StraightPiece (P : Plan) (f : Fold P.word) (l r : ℕ) :=
  ∃ v ∈ dirs, (∀ i, l ≤ i → i < r → P.Directed f i v) ∧
    ∀ j k, l ≤ j → j ≤ k → k ≤ r →
      supDist (P.origin f 10 k) (shift (P.origin f 10 j) v (P.nominal j k)) ≤
        ((k:ℤ)-j)*P.drift

theorem straight_pieces (P : Plan) (f : Fold P.word) (S : P.Scaled)
    (low : 672*(P.size.ceiling-f.score) < P.size.mobile) :
    ∃ D : Finset ℕ, D.card*3 ≤ 400*(P.size.ceiling-f.score) ∧
      ∀ l r, l ≤ r → r < P.size.groups → (∀ i, l ≤ i → i ≤ r → i ∉ D) →
        (∀ i, l ≤ i → i < r → P.internal i) → P.StraightPiece f l r := by
  have h : Program.Block 10 := .inr (.inl rfl)
  obtain ⟨D,c,ok⟩ := P.mobile_clusters f low h
  refine ⟨D,c,?_⟩
  intro l r le len kept M
  have legs (i) (a : l ≤ i) (b : i < r) : P.Leg f low h i :=
    ⟨ok i (by omega) (kept i a b.le),ok (i+1) (by omega) (kept (i+1) (by omega) b),M i a b⟩
  obtain ⟨u,z,R⟩ := P.piece_axis f low h S le legs
  refine ⟨u,z,R,fun x y i e g => accumulating S e ?_⟩
  exact fun t a b => ⟨R t (by omega) (by omega),M t (by omega) (by omega)⟩

end SquareHP.Rails.Size.Plan
