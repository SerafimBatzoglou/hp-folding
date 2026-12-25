module

public import HP3D.Subdivision

/-! From a strictly positive contact estimate on homogeneous blocks to a single
fixed H count on which the best bridge works on every gap pattern. -/
@[expose] public section
namespace HP3D

variable {J : Type} [Fintype J]

/-- Each input can be marked, and any contiguous part of an admissible
marked block is admissible with its inherited marks. -/
structure Family (J : Type) where
  valid : Marked J → Prop
  mark : ∀ a : Gaps, ∃ v, valid v ∧ raw v = a
  inheritMarks : ∀ {u v}, valid v → u <:+: v → valid u

def span (q base n : ℕ) := q^n * base

theorem span_next (q base n : ℕ) : span q base (n+1) = q * span q base n := by
  rw [span,span,pow_succ',mul_assoc]

theorem span_pos {q base : ℕ} (hq : 0 < q) (hb : 0 < base) (n : ℕ) : 0 < span q base n :=
  Nat.mul_pos (pow_pos hq _) hb

variable (F : Family J) (k : ℕ) {q base : ℕ}

noncomputable def setup (hq : 0 < q) (hb : 0 < base) :
    Scales (Marked J) (Fin q) J where
  valid n v := F.valid v ∧ v.length = span q base n
  child n v i := piece v (span q base n) i.val
  freq := density
  gain v := surplus k v / v.length
  closed := by
    rintro n v ⟨a,b⟩ i
    rw [span_next] at b
    exact ⟨F.inheritMarks a (piece_infix _ _ _),piece_length b i⟩
  bounds := by
    rintro n v ⟨_,h⟩ j
    have p : (0:ℝ) < v.length := by rw [h]; exact_mod_cast span_pos hq hb n
    unfold density mass
    exact ⟨by positivity,(div_le_one p).mpr (by exact_mod_cast List.countP_le_length)⟩
  mean := by
    rintro n v ⟨_,h⟩ j
    rw [span_next] at h
    obtain ⟨a,b⟩ := mean_reduce (mass j) hq h
    unfold density
    rw [a,b,piece_sum _ (by intros; simp [mass]) hq h]
  join := by
    rintro n v ⟨_,h⟩
    rw [span_next] at h
    obtain ⟨a,b⟩ := mean_reduce (surplus k) hq h
    rw [a,b]
    exact div_le_div_of_nonneg_right (nonempty_piece_le _ (surplus_add k) hq h)
      (Nat.cast_nonneg _)

omit [Fintype J] in
theorem surplus_floor (v : Marked J) (h : 0 < v.length) :
    -(1057680:ℝ) ≤ surplus k v / (v.length:ℝ) := by
  have e : (raw v).length = v.length := List.length_map _
  have a := gain_floor k (raw v)
  rw [e] at a
  have b : (-1057680:ℤ) * v.length ≤ 10 * gain k (raw v) := by omega
  rw [le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < v.length)]
  unfold surplus
  exact_mod_cast b

/-- The fixed-size conclusion needed for the global construction. -/
def FixedBlock (k m : ℕ) :=
  0 < m ∧ ∀ a : Gaps, a.length = m → 0 ≤ gain k a

/-- At an admissible block with q equal pieces, every mask has frequency within
ε of its block mean on each piece. The local score must beat the price by
1 / 235040 contacts per H, less than the 1 / 100000 in the comparison. -/
def LocalEstimate (q base : ℕ) (ε : ℝ) :=
  ∀ (m : ℕ) (v : Marked J), base ≤ m → F.valid v → v.length = q*m →
    (∀ (i : Fin q) (j : J), |density (piece v m i.val) j - density v j| < ε) →
    (v.length:ℝ) ≤ surplus k v

theorem fixed_block {ε : ℝ} (hq : 0 < q) (hb : 0 < base) (e : 0 < ε)
    (estimate : LocalEstimate F k q base ε) :
    ∃ m, FixedBlock k m := by
  let _inst : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let s := setup F k hq hb
  have lo : ∀ v, s.valid 0 v → -(1057680:ℝ) ≤ s.gain v := by
    rintro v ⟨_,h⟩
    exact surplus_floor k v (h.symm ▸ span_pos hq hb 0)
  have hi : ∀ n v, s.valid (n+1) v → s.Uniform ε n v → 1 ≤ s.gain v := by
    rintro n v ⟨a,h⟩ un
    have p : 0 < v.length := h.symm ▸ span_pos hq hb (n+1)
    have b : base ≤ span q base n :=
      Nat.le_mul_of_pos_left _ (pow_pos hq _)
    rw [span_next] at h
    exact (one_le_div (by exact_mod_cast p : (0:ℝ) < v.length)).mpr
      (estimate _ v b a h un)
  obtain ⟨N,r⟩ := s.fixed_size e lo hi
  refine ⟨span q base N,span_pos hq hb _,?_⟩
  intro a len
  obtain ⟨v,hv,rfl⟩ := F.mark a
  rw [raw,List.length_map] at len
  have pos := r N le_rfl v ⟨hv,len⟩
  have l : 0 < v.length := len.symm ▸ span_pos hq hb N
  have t : (0:ℝ) < surplus k v :=
    (div_pos_iff_of_pos_right (by exact_mod_cast l : (0:ℝ) < v.length)).mp pos
  unfold surplus at t
  have a' : (0:ℝ) < (gain k (raw v) : ℝ) := by linarith only [t]
  exact_mod_cast a'.le

end HP3D
