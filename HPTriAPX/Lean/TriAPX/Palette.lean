module
public import TriAPX.Synchronized

/-! Encode the three coordinates by positive marker numbers. The same
palette size works for every length. An offset permits disjoint banks. -/
@[expose] public section
namespace TriAPX.Code

def digit {r : ℕ} (a : Fin r) (b : ℕ) := a.val + r*b

theorem digit_bound {r b c : ℕ} (a : Fin r) (bc : b < c) : digit a b < r*c := by
  have t := Nat.mul_le_mul_left r (Nat.succ_le_of_lt bc)
  rw [Nat.mul_succ] at t
  unfold digit
  omega

theorem digit_unique {r b c : ℕ} {a d : Fin r} (h : digit a b = digit d c) :
    a = d ∧ b = c := by
  unfold digit at h
  have e := congrArg (· % r) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt d.isLt] at e
  rw [e] at h
  exact ⟨Fin.ext e,Nat.mul_left_cancel (Nat.zero_lt_of_lt a.isLt) (Nat.add_left_cancel h)⟩

def number (x : Alphabet) := digit x.1 (digit x.2.1 x.2.2.val)
def palette := q*(q*q)

theorem number_bound (x : Alphabet) : number x < palette :=
  digit_bound _ (digit_bound _ x.2.2.isLt)

theorem number_inj : Function.Injective number := by
  intro x y eq
  obtain ⟨e,g⟩ := digit_unique eq
  obtain ⟨i,j⟩ := digit_unique g
  exact Prod.ext e (Prod.ext i (Fin.ext j))

def labels (base n i : ℕ) := base + 1 + number (string n i)

theorem label_range (base n i : ℕ) :
    base < labels base n i ∧ labels base n i ≤ base + palette := by
  have t := number_bound (string n i)
  unfold labels
  omega

theorem label_sync (base n : ℕ) : Sync (labels base n) n := by
  intro a b c ab bc cn M m u
  refine string_spec n a b c ab bc cn M ⟨m.size,?_,m.strict⟩ u
  intro e he
  exact number_inj (Nat.add_left_cancel (m.equal e he))

theorem label_accuracy {base n : ℕ} {M : Pairs} (m : Alignment (labels base n) n M) :
    3 * (holes n M).card ≤ 4 * (n-M.card) :=
  m.deletion (label_sync base n)

end TriAPX.Code
