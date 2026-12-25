module

public import HP3D.Blocks
public import HP3D.Energy

/-! Realize a fixed-arity subdivision of marked gap strings.
The marks can depend on the entire input. No probabilistic hypothesis is used. -/
@[expose] public section
namespace HP3D

variable {α : Type} {q m : ℕ}

def piece (v : List α) (m i : ℕ) : List α := (v.drop (i*m)).take m

theorem piece_infix (v : List α) (m i : ℕ) : piece v m i <:+: v := by
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem piece_length {v : List α} (h : v.length = q*m) (i : Fin q) :
    (piece v m i.val).length = m := by
  have t := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at t
  rw [piece,List.length_take,List.length_drop]
  omega

/-- A superadditive function may have negative value on the empty string. -/
theorem nonempty_piece_le (f : List α → ℝ) (add : ∀ a b, f a + f b ≤ f (a ++ b))
    (pos : 0 < q) {v : List α} (h : v.length = q*m) :
    ∑ i : Fin q, f (piece v m i.val) ≤ f v := by
  induction q generalizing v with
  | zero => omega
  | succ q ih =>
    rw [Nat.succ_mul] at h
    have rem : (v.drop m).length = q*m := by rw [List.length_drop]; omega
    have e (i : Fin q) : piece v m i.succ.val = piece (v.drop m) m i.val := by
      simp only [piece,Fin.val_succ, Nat.succ_mul, List.drop_drop, Nat.add_comm m]
    rw [Fin.sum_univ_succ]
    simp_rw [e]
    have a : piece v m (0 : Fin (q+1)).val = v.take m := by simp [piece]
    rw [a]
    by_cases t : q = 0
    · subst q
      simp at h
      simp [List.take_of_length_le (show v.length ≤ m by omega)]
    have u := add (v.take m) (v.drop m)
    rw [List.take_append_drop] at u
    exact le_trans (add_le_add le_rfl (ih (by omega) rem)) u

theorem piece_sum (f : List α → ℝ) (add : ∀ a b, f (a ++ b) = f a + f b)
    (pos : 0 < q) {v : List α} (h : v.length = q*m) :
    ∑ i : Fin q, f (piece v m i.val) = f v := by
  apply le_antisymm
  · exact nonempty_piece_le f (fun a b => (add a b).symm.le) pos h
  have neg := nonempty_piece_le (fun a => -f a)
    (fun a b => by simp only [add,neg_add]; exact le_rfl) pos h
  rwa [Finset.sum_neg_distrib, neg_le_neg_iff] at neg

theorem mean_reduce (f : List α → ℝ) (pq : 0 < q)
    {v : List α} (h : v.length = q*m) :
    (∑ i : Fin q, f (piece v m i.val) / (piece v m i.val).length) =
      (∑ i : Fin q, f (piece v m i.val)) / m ∧
    Fintype.card (Fin q) * (f v / (v.length:ℝ)) = f v / m := by
  constructor
  · simp_rw [piece_length h, div_eq_mul_inv, Finset.sum_mul]
  · rw [Fintype.card_fin,h,Nat.cast_mul,mul_div_assoc',mul_div_mul_left _ _ (show (q:ℝ) ≠ 0 by positivity)]

variable {J : Type}

abbrev Marked (J : Type) := List (ℕ × (J → Bool))

def raw (x : Marked J) := x.map Prod.fst

def mass (j : J) (x : Marked J) : ℝ := (x.countP (fun t => t.2 j) : ℝ)

noncomputable def density (x : Marked J) (j : J) := mass j x / (x.length:ℝ)

noncomputable def surplus (k : ℕ) (x : Marked J) : ℝ := 10 * (gain k (raw x) : ℝ)

theorem surplus_add (k : ℕ) (x y : Marked J) :
    surplus k x + surplus k y ≤ surplus k (x ++ y) := by
  have t : gain k (raw x) + gain k (raw y) ≤ gain k (raw x ++ raw y) := by
    have := gain_add k (raw x) (raw y)
    omega
  have t' : (gain k (raw x) : ℝ) + gain k (raw y) ≤ gain k (raw x ++ raw y) := by
    exact_mod_cast t
  have e : raw (x ++ y) = raw x ++ raw y := List.map_append
  unfold surplus
  rw [e,← mul_add]
  exact mul_le_mul_of_nonneg_left t' (by norm_num)

end HP3D
