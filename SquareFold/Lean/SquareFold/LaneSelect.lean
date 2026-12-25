module

public import SquareFold.LaneView

/-! Each arm is a bit set of unrolled ranks. Extract the next rank
without scanning individual positions. -/
@[expose] public section
namespace SquareFold.Lane

def T : ℕ := 2^120

def first (x : ℕ) := x &&& (T-x)
def tail (x : ℕ) := x - first x

def front (n x : ℕ) := x &&& (broadcast n T - x)
def pop (n x : ℕ) := x - front n x

variable {x y n k : ℕ} {f : ℕ → ℕ}

theorem first_le (x : ℕ) : first x ≤ x := Nat.and_le_left

theorem front_view (p : View n x f) (h : ∀ i, i < n → f i ≤ T) :
    View n (front n x) (fun i => first (f i)) :=
  p.band ((broadcast_view n (by decide : T < B)).minus p h)

theorem pop_view (p : View n x f) (h : ∀ i, i < n → f i ≤ T) :
    View n (pop n x) (fun i => tail (f i)) :=
  p.minus (front_view p h) (fun _ _ => first_le _)

theorem factor (lo : 0 < x) (hi : x < 2^k) :
    ∃ r a : ℕ, r < k ∧ x = 2^(r+1)*a + 2^r := by
  induction k generalizing x with
  | zero => simp at hi; omega
  | succ k ih =>
    by_cases odd : x%2=1
    · exact ⟨0,x/2,by omega,by omega⟩
    rw [pow_succ] at hi
    obtain ⟨r,a,b,e⟩ := ih (x := x/2) (by omega) (by omega)
    refine ⟨r+1,a,by omega,?_⟩
    rw [pow_succ' 2 (r+1),Nat.mul_assoc,pow_succ' 2 r]
    rw [pow_succ' 2 r] at e
    omega

theorem first_exact {r a : ℕ} (h : x = 2^(r+1)*a + 2^r) (u : x < T) :
    first x = 2^r := by
  have p := Nat.two_pow_pos r
  have l : 2^r < 2^(r+1) := by rw [pow_succ]; omega
  have w : 2^r < 2^120 := by unfold T at u; omega
  have d : r < 120 := by
    by_contra! e
    exact w.not_ge (Nat.pow_le_pow_right (by decide) e)
  have bit (j : ℕ) : (T-x).testBit j = (decide (j<120) && !(x-1).testBit j) := by
    have v := Nat.testBit_two_pow_sub_succ (x := x-1) (n := 120) (by unfold T at u; omega) j
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at v
    exact v
  apply Nat.eq_of_testBit_eq
  intro j
  rw [first,Nat.testBit_and,bit,h,Nat.testBit_two_pow_mul_add _ l]
  rw [show 2^(r+1)*a + 2^r - 1 = 2^(r+1)*a+(2^r-1) by omega,
    Nat.testBit_two_pow_mul_add _ (by omega : 2^r-1 < 2^(r+1)),
    Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
  by_cases q : j < r+1
  · rw [ite_eq_left q,ite_eq_left q]
    by_cases a : r = j
    · subst j; simp [d]
    simp [a]
  rw [ite_eq_right q,ite_eq_right q]
  have e : r ≠ j := by omega
  cases (a.testBit (j-(r+1))) <;> simp [e]

theorem first_pow (h : x ≠ 0) (u : x < T) : ∃ r < 120, first x = 2^r := by
  obtain ⟨r,a,t,e⟩ := factor (k := 120) (Nat.pos_of_ne_zero h) u
  exact ⟨r,t,first_exact e u⟩

theorem first_ne (h : x ≠ 0) (u : x < T) : first x ≠ 0 := by
  obtain ⟨r,_,e⟩ := first_pow h u
  rw [e]
  exact (Nat.two_pow_pos _).ne'

theorem tail_le (x : ℕ) : tail x ≤ x := Nat.sub_le _ _

theorem first_inc (u : x < T) (h : tail x ≠ 0) : first x < first (tail x) := by
  obtain ⟨r,a,_,e⟩ := factor (k := 120) (x := x) (by have := tail_le x; omega) u
  have fe := first_exact e u
  have rest : tail x = 2^(r+1)*a := by rw [tail,fe,e,Nat.add_sub_cancel]
  obtain ⟨s,b,_,eq⟩ := factor (k := 120) (x := tail x) (Nat.pos_of_ne_zero h)
    ((tail_le x).trans_lt u)
  rw [fe,first_exact eq ((tail_le x).trans_lt u)]
  apply Nat.pow_lt_pow_right (by decide)
  by_contra! bad
  have van : (tail x).testBit s = false := by
    rw [rest,← Nat.add_zero (2^(r+1)*a),
      Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos (r+1)),ite_eq_left (by omega : s < r+1)]
    simp
  have bnd : 2^s < 2^(s+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [eq,Nat.testBit_two_pow_mul_add _ bnd,ite_eq_left (by omega : s < s+1),
    Nat.testBit_two_pow] at van
  simp at van

end SquareFold.Lane
