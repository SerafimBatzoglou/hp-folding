module

public import SquareFold.FlagScreen

/-! Reusable filtering of the integer counts. A numerical checker only
needs to rule out the particular tuple of counts of a counterexample. -/
@[expose] public section
namespace SquareFold.Middle
namespace Filters

abbrev Test := ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool

def walk (test : Test) (m N L T : ℤ) : ℕ → ℤ → Bool
  | 0,x => beyond m N L T (2*x)
  | k+1,x => beyond m N L T (2*x) ||
      (decide (0 < T-2*x) &&
       allBetween (least m N L T x) (last L T x) (test m N L T x) &&
       walk test m N L T k (x+1))

def checked (test : Test) (depth : ℕ) (m N L T : ℤ) : Bool :=
  decide (38 ≤ m ∧ 0 < L ∧ 5*T ≤ 7*L ∧ T^2 ≤ 2*N*L) &&
  walk test m N L T depth ((L+1)/2)

def both (test : Test) (depth : ℕ) (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  checked test depth m m r T && checked test depth m r m T

variable {m N L T b a u : ℤ} {test : Test}

theorem walk_accept (ok : Regular m N L T) (order : b ≤ a)
    (h : Possible m N L T b a u) (inc : v L T b a ≤ 4*L)
    {x : ℤ} {k : ℕ} (lo : L ≤ 2*x) (hi : x ≤ b)
    (pass : walk test m N L T k x = true) : test m N L T b a = true := by
  have neg := negative (show L ≤ 2*b by omega) ok.size ok.positive (gap_pos ok order h) h
  induction k generalizing x with
  | zero => exact absurd (beyond_nonneg pass (by omega)) neg.not_ge
  | succ k ih =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases pass with tail|⟨⟨d,one⟩,more⟩
    · exact absurd (beyond_nonneg tail (by omega)) neg.not_ge
    rcases hi.eq_or_lt with rfl|lt
    · apply between one
      · have lim := h.limit
        unfold j at lim
        unfold least
        apply Int.add_one_le_of_lt
        rw [Int.ediv_lt_iff_lt_mul d,mul_comm a]
        omega
      have size := ok.size
      have pos := ok.positive
      unfold last
      rw [Int.le_ediv_iff_mul_le (by omega),mul_comm a]
      unfold v at inc
      omega
    exact ih (by omega) (by omega) more

theorem accepted {depth : ℕ} (ok : checked test depth m N L T = true)
    (base : L ≤ 2*b) (order : b ≤ a)
    (h : Possible m N L T b a u) (inc : v L T b a ≤ 4*L) : test m N L T b a = true := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact walk_accept ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,ok.1.2.2.2⟩ order h inc
    (by omega) (by omega) ok.2

def noFlags (N L T b a U : ℤ) : Bool :=
  let K := 2*U-(N*L+2*a*b-T*(a+b))
  decide (4*U < v L T b a) ||
    (decide (b < a) && allBetween 0 (peakFlag K) fun i =>
      let t := -2*(v L T b a-4*U-2*(N-a))
      decide (t < expense (N-a) (L-b) (2*b-L) i 0 ∧
              t < expense (N-a) (L-b) (2*b-L) i i))

theorem eliminated {U : ℤ} (hu : u ≤ U) (right : v L T b a ≤ 4*u)
    (align : flags N L T b a u) (ok : noFlags N L T b a U = true) : False := by
  simp only [noFlags,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with small|⟨lt,all⟩
  · omega
  obtain ⟨i,z,lo,ord,lim,cost⟩ := align lt
  have hi := flag_bound (i := i) (K := 2*U-(N*L+2*a*b-T*(a+b))) (by omega)
  have e := of_decide_eq_true (between all (by omega) hi)
  have bad := extremes lo ord e.1 e.2
  omega

end Filters
end SquareFold.Middle
