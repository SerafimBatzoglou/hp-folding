module

public import SquareFold.Window

/-! The residual even-gap splits end in a four-symbol alphabet. Only
lower bounds for long gaps can be used by the drawing verifier. -/
@[expose] public section
namespace SquareFold.Circle

/-- Preserve lengths one and two exactly. Reduce larger odd lengths
to three and larger even lengths to four. Zero handles empty sums. -/
def digit (d : ℕ) := if d ≤ 2 then d else 3+(d+1)%2

theorem digit_le (d : ℕ) : digit d ≤ d := by unfold digit; split <;> omega
theorem digit_four (d : ℕ) : digit d ≤ 4 := by unfold digit; split <;> omega
theorem digit_pos {d : ℕ} (h : 0 < d) : 0 < digit d := by unfold digit; split <;> omega
theorem digit_exact {d : ℕ} (h : digit d ≤ 2) : digit d = d := by
  unfold digit at h
  split at h
  · exact ite_eq_left ‹d ≤ 2›
  · omega

@[simp] theorem digit_one (d : ℕ) : digit d = 1 ↔ d = 1 := by
  unfold digit
  split <;> omega

@[simp] theorem digit_parity (d : ℕ) : digit d % 2 = d % 2 := by
  unfold digit
  split <;> omega

theorem digit_fixed {d : ℕ} (h : d ≤ 4) : digit d = d := by
  unfold digit
  split <;> omega

@[simp] theorem digit_digit (d : ℕ) : digit (digit d) = digit d :=
  digit_fixed (digit_four d)

/-- Merging gaps and reducing them can be done in either order.
This is the compatibility needed when a projection skips sites. -/
theorem digit_add (a b : ℕ) : digit (digit a + digit b) = digit (a+b) := by
  unfold digit
  split_ifs <;> omega

theorem sum_le (ds : List ℕ) : (ds.map digit).sum ≤ ds.sum := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (digit_le _) ih

theorem sum_digit (ds : List ℕ) : digit (ds.map digit).sum = digit ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,← digit_add (digit d) (ds.map digit).sum,
      ih,digit_digit,digit_add]

theorem sum_exact {ds : List ℕ} (h : (ds.map digit).sum ≤ 2) :
    (ds.map digit).sum = ds.sum := by
  have e := (digit_exact (show digit (ds.map digit).sum ≤ 2 from (digit_le _).trans h)).symm
  rw [sum_digit] at e
  exact e.trans (digit_exact (e.symm.le.trans h))

theorem sum_parity (ds : List ℕ) : (ds.map digit).sum % 2 = ds.sum % 2 := by
  rw [← digit_parity (ds.map digit).sum,sum_digit,digit_parity]

def lower {n : ℕ} (g : Fin n → ℕ) := fun i => digit (g i)

@[simp] theorem units_lower {n : ℕ} (g : Fin n → ℕ) : units (lower g) = units g := by
  simp only [units,lower,digit_one]

theorem valid_lower {m j n : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}
    (h : valid m j c g) : valid m j c (lower g) := by
  obtain ⟨a,b,p,r,s⟩ := h
  exact ⟨a,b,fun i => digit_pos (p i),fun i => by simpa only [lower,digit_parity] using r i,
    by rwa [units_lower]⟩

def compressed (b : Bound) : Bound := fun n c g => b n c (lower g)

def FiniteCoverage (b : Bound) : Prop :=
  ∀ m j, eligible m j → ∀ n c g, valid (n := n) m j c g →
    (∀ i, g i ≤ 4) → need m j (units g) ≤ b n c g

theorem coverage_iff (b : Bound) : Coverage (compressed b) ↔ FiniteCoverage b := by
  constructor
  · intro h m j hm n c g vg hg
    have z := h m j hm n c g vg
    have eq : lower g = g := funext fun i => digit_fixed (hg i)
    simpa only [compressed,eq] using z
  · intro h m j hm n c g vg
    have z := h m j hm n c (lower g) (valid_lower vg) (fun _ => digit_four _)
    rw [units_lower] at z
    exact z

theorem length_bound {m j n : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}
    (e : eligible m j) (v : valid m j c g) : 6 ≤ n ∧ n ≤ 52 := by
  have := v.1
  unfold eligible at e
  omega

end SquareFold.Circle
