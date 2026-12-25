module

public import SquareHP.NoTurn

/-! Uniform choice of one signed axis over an arbitrary retained
    interval, including a singleton and a single leg. -/
@[expose] public section
namespace SquareHP

def shift (p v : Site) (n : ℤ) : Site := (p.1+n*v.1,p.2+n*v.2)

theorem Bearing.error {p q v : Site} {t δ n : ℤ} (B : Bearing p q v t δ)
    (a : n ≤ t) (b : t-n ≤ δ) : supDist q (shift p v n) ≤ δ := by
  have u := B.unit
  have c := B.time
  have d := B.close
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at u
  unfold Box.dist at c
  rcases u with rfl|rfl|rfl|rfl <;> simp [shift,supDist,advance] at d ⊢ <;> omega

theorem shift_error {p q x v : Site} {a b c d : ℤ} (u : supDist q (shift p v a) ≤ c)
    (t : supDist x (shift q v b) ≤ d) : supDist x (shift p v (a+b)) ≤ c+d := by
  simp only [supDist,shift,add_mul] at u t ⊢
  omega

namespace Rails.Size.Plan
variable (P : Plan) (f : Fold P.word)
  (low : 672*(P.size.ceiling-f.score) < P.size.mobile) (h : Program.Block 10)

def spanZ (i : ℕ) : ℤ := (P.z 10 i : ℤ)+P.z 10 (i+1)
def nominal (j k : ℕ) : ℤ := ∑ i ∈ Finset.Ico j k, P.spanZ i

def Directed (j : ℕ) (v : Site) :=
  Bearing (P.origin f 10 j) (P.origin f 10 (j+1)) v (P.flight 10 j) P.drift

theorem piece_axis (S : P.Scaled) {j k : ℕ} (le : j ≤ k)
    (legs : ∀ i, j ≤ i → i < k → P.Leg f low h i) :
    ∃ v ∈ dirs, ∀ i, j ≤ i → i < k → P.Directed f i v := by
  induction k, le using Nat.le_induction with
  | base => exact ⟨(1,0),by decide,fun _ u z => False.elim (z.not_ge u)⟩
  | succ k le ih =>
    obtain ⟨v,d,t⟩ := ih (fun i u z => legs i u (by omega))
    have L := legs k le (by omega)
    obtain ⟨w,W⟩ := L.bearing S
    refine ⟨w,W.unit,fun i u z => ?_⟩
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|lt
    · exact W
    · have prev : j ≤ k-1 := by omega
      have eq : k-1+1 = k := by omega
      have R : P.Leg f low h (k-1+1) := by rwa [eq]
      have U : P.Directed f (k-1+1) w := by rw [eq]; exact W
      have same := (legs (k-1) prev (by omega)).no_turn R S (t (k-1) prev (by omega)) U
      rw [← same]
      exact t i u lt

end Rails.Size.Plan
end SquareHP
