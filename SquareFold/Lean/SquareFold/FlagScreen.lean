module

public import SquareFold.Flags

/-! For a fixed b, retain only the interval of a allowed by j and v.
The cubic cutoff handles all sufficiently large b in a single test. -/
@[expose] public section
namespace SquareFold.Middle

def last (L T b : ℤ) := (4*L+4*b^2)/(2*(L+2*b-T))

def fixed (m N L T b : ℤ) : Bool :=
  decide (0 < T-2*b) && allBetween (least m N L T b) (last L T b) (rejected m N L T b)

def sweep (m N L T : ℤ) : ℕ → ℤ → Bool
  | 0,x => beyond m N L T (2*x)
  | k+1,x => beyond m N L T (2*x) ||
      (fixed m N L T x && sweep m N L T k (x+1))

def tested (m N L T : ℤ) : Bool :=
  decide (38 ≤ m ∧ 0 < L ∧ 5*T ≤ 7*L ∧ T^2 ≤ 2*N*L) &&
  sweep m N L T 12 ((L+1)/2)

def pairTest (i : Fin 292) : Bool :=
  let m : ℤ := ((entry i).1-1)/2
  let r : ℤ := (entry i).1/2
  let T : ℤ := 2*(entry i).2-1
  tested m m r T && tested m r m T

variable {m N L T b a u : ℤ}

theorem fixed_false (ok : Regular m N L T) (base : L ≤ 2*b)
    (h : Possible m N L T b a u) (inc : v L T b a ≤ 4*L)
    (align : flags N L T b a u) (test : fixed m N L T b = true) : False := by
  rw [fixed,Bool.and_eq_true,decide_eq_true_eq] at test
  apply rejected_false h align
  apply between test.2
  · have lim := h.limit
    unfold j at lim
    unfold least
    apply Int.add_one_le_of_lt
    rw [Int.ediv_lt_iff_lt_mul test.1,mul_comm a]
    omega
  have size := ok.size
  have pos := ok.positive
  unfold last
  rw [Int.le_ediv_iff_mul_le (by omega),mul_comm a]
  unfold v at inc
  omega

theorem sweep_excludes (ok : Regular m N L T) (order : b ≤ a)
    (h : Possible m N L T b a u) (inc : v L T b a ≤ 4*L)
    (align : flags N L T b a u) {x : ℤ} {k : ℕ} (lo : L ≤ 2*x) (hi : x ≤ b)
    (test : sweep m N L T k x = true) : False := by
  have neg := negative (show L ≤ 2*b by omega) ok.size ok.positive (gap_pos ok order h) h
  induction k generalizing x with
  | zero => exact neg.not_ge (beyond_nonneg test (by omega))
  | succ k ih =>
    rw [sweep,Bool.or_eq_true,Bool.and_eq_true] at test
    rcases test with all|⟨one,more⟩
    · exact neg.not_ge (beyond_nonneg all (by omega))
    rcases hi.eq_or_lt with rfl|lt
    · exact fixed_false ok lo h inc align one
    exact ih (by omega) (by omega) more

theorem tested_excludes (ok : tested m N L T = true) (base : L ≤ 2*b)
    (order : b ≤ a) (h : Possible m N L T b a u) (inc : v L T b a ≤ 4*L)
    (align : flags N L T b a u) : False := by
  simp only [tested,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact sweep_excludes ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,ok.1.2.2.2⟩ order h inc align
    (by omega) (by omega) ok.2

end SquareFold.Middle
