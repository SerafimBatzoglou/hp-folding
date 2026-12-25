module

public import HP3D.Parallel

/-! Prices indexed by the previous tile and 22−k input bits. For
each of 1024 fixed low words we check all 4096 continuations. -/
@[expose] public section
namespace HP3D.Lower.Menu
open HP3D.Parallel

abbrev Pages := Bool → Tile → ℕ → ℕ
def cols (i : Tile) := 2^(10-size i)
def rows (i : Tile) := 2^(12-size i)

theorem dims : ∀ i : Tile, cols i * 2^size i = 1024 ∧ rows i * 2^size i = 4096 ∧
    0 < cols i ∧ 0 < rows i := by decide +kernel

/-- Store complements to replace per-digit subtraction by addition. -/
def fromPage (w j : ℕ) := 511 - digit w j % 512
def potential (d : Pages) (p : Bool) (i : Tile) (m : ℕ) :=
  fromPage (d p i (m % cols i)) (m / cols i % 4096)

theorem potential_le (d : Pages) (p : Bool) (i : Tile) (m : ℕ) :
    potential d p i m ≤ 511 := Nat.sub_le ..

def source (d : Pages) (p : Bool) (i : Tile) (x : ℕ) :=
  repeatBlock (pack (fun t => fromPage (d p i (x % cols i)) (x / cols i + 2^size i*t))
    (rows i)) (rows i) (size i)

def target (d : Pages) (p : Bool) (j : Tile) (x : ℕ) :=
  d (!p) j (x >>> size j) &&& stripe 511

theorem mod_period {x b c : ℕ} (h : x < b) (l : 0 < c) (z : ℕ) :
    (x + b*z) % (c*b) = x + b*(z % c) := by
  have t : x + b*(z % c) < c*b := by
    calc
      _ < b + b*(z % c) := Nat.add_lt_add_right h _
      _ = (z % c + 1)*b := by rw [Nat.succ_mul,mul_comm b (z % c),add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt _ l)
  conv => lhs; arg 1; arg 2; arg 2; rw [← Nat.mod_add_div z c]
  rw [mul_add,← mul_assoc b c,mul_comm b c,← add_assoc,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt t]

theorem source_digit (d : Pages) (p : Bool) (i : Tile) {x : ℕ} (h : x < 1024) (z : ℕ) :
    digit (source d p i x) (z % 4096) = potential d p i (x + 1024*z) := by
  obtain ⟨a,b,c,e⟩ := dims i
  have r : x / cols i < 2^size i := (Nat.div_lt_iff_lt_mul c).mpr (by rw [mul_comm,a]; exact h)
  let f := fun t => fromPage (d p i (x % cols i)) (x / cols i + 2^size i*t)
  have v : ∀ t < rows i, f t < R := by intro t _; unfold f fromPage R; omega
  obtain ⟨u,g⟩ := pack_spec v
  have l : z % 4096 < rows i * 2^size i := by rw [b]; omega
  unfold source
  rw [(repeat_spec u (size i)).2 _ l,g _ (Nat.mod_lt _ e)]
  have dvd : rows i ∣ 4096 := ⟨_,b.symm⟩
  rw [Nat.mod_mod_of_dvd z dvd,potential,← a,mul_assoc,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ c,← b,mod_period r e]

theorem target_digit (d : Pages) (p : Bool) (j : Tile) {x : ℕ} (h : x < 1024) (z : ℕ) :
    digit (target d p j x) (z % 4096) +
      potential d (!p) j ((x + 1024*z) >>> size j) = 511 := by
  obtain ⟨a,_,c,_⟩ := dims j
  have w : 0 < 2^size j := by positivity
  have r : x / 2^size j < cols j := (Nat.div_lt_iff_lt_mul w).mpr (by rw [a]; exact h)
  have e : (x+1024*z) >>> size j = x / 2^size j + cols j * z := by
    rw [Nat.shiftRight_eq_div_pow,← a,mul_comm (cols j),mul_assoc,
      Nat.add_mul_div_left _ _ w]
  rw [target,masked (by omega),Nat.shiftRight_eq_div_pow,e,potential,fromPage,
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ c,Nat.div_eq_of_lt r,zero_add,Nat.mod_eq_of_lt r]
  omega

end HP3D.Lower.Menu
