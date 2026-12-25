module

public import HP3D.Independent

/-! Uniform rates on offset windows of length n*m, including
windows starting in the middle of an aligned piece. -/
@[expose] public section
namespace HP3D.Profile
open Finset Filter Topology
noncomputable section

theorem count_add (f : Test) (a : Gaps) (s n m : ℕ) :
    count f a s (n+m) = count f a s n + count f a (s+n) m := by
  simp only [count,sum_range_add,add_assoc]

theorem count_max (f : Test) (a : Gaps) (s n : ℕ) : count f a s n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum (fun _ _ => by split <;> omega)
    _ = _ := by simp

theorem mean_bounds (f : Test) (a : Gaps) (s n : ℕ) :
    0 ≤ mean f a s n ∧ mean f a s n ≤ 1 := by
  unfold mean
  refine ⟨by positivity,?_⟩
  by_cases z : n = 0
  · simp [z]
  exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast count_max f a s n)

theorem moved (f : Test) (a : Gaps) (s n d : ℕ) :
    |(count f a (s+d) n : ℝ) - count f a s n| ≤ d := by
  have h := count_add f a s d n
  rw [add_comm d n,count_add] at h
  have := count_max f a s d
  have := count_max f a (s+n) d
  rw [abs_le]
  have v : (count f a s n:ℝ) ≤ count f a (s+d) n + (d:ℝ) := by
    exact_mod_cast (show count f a s n ≤ count f a (s+d) n + d by omega)
  have w : (count f a (s+d) n:ℝ) ≤ count f a s n + (d:ℝ) := by
    exact_mod_cast (show count f a (s+d) n ≤ count f a s n + d by omega)
  constructor <;> linarith only [v,w]

namespace Sample
variable (t : Sample) {f : Test}

def span := t.n*t.m

theorem mpos : 0 < t.m := t.pos.trans_le t.big
theorem span_pos : 0 < t.span := Nat.mul_pos t.pos t.mpos
theorem width_span : t.width = t.n*t.span := by unfold width span; ring

theorem aligned (g : t.Good f) (j k : ℕ) (e : j+k ≤ arity t.n) :
    |(count f t.a (t.s+j*t.m) (k*t.m) : ℝ) - (k:ℝ)*t.m*t.overall f| ≤
      (k:ℝ)*t.m*(1/(t.n:ℝ)) := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have r : 0 < (t.m:ℝ) := by exact_mod_cast t.mpos
    have h := g (j+k) (by omega)
    rw [part,mean,div_sub' r.ne',abs_div,abs_of_pos r,div_lt_iff₀ r] at h
    rw [Nat.succ_mul,count_add,Nat.cast_add,Nat.cast_succ,
      show t.s+j*t.m+k*t.m=t.s+(j+k)*t.m by rw [add_mul,add_assoc]]
    have v := ih (by omega)
    rw [abs_le] at v ⊢
    rw [abs_lt] at h
    constructor <;> linarith

theorem rolling (g : t.Good f) (b : ℕ) (e : b+t.span ≤ t.len) :
    |mean f t.a (t.s+b) t.span - t.overall f| ≤ 2*(1/(t.n:ℝ)) := by
  let j := b / t.m
  let d := b % t.m
  have de : j*t.m+d = b := Nat.div_add_mod' b t.m
  have l : d < t.m := Nat.mod_lt b t.mpos
  have a : j+t.n ≤ arity t.n := by
    apply le_of_mul_le_mul_right _ t.mpos
    unfold span len at e
    rw [Nat.add_mul]; omega
  have h := t.aligned g j t.n a
  have u := moved f t.a (t.s+j*t.m) t.span d
  rw [add_assoc,de] at u
  have p : 0 < (t.span:ℝ) := by exact_mod_cast t.span_pos
  have q : (t.span:ℝ) * (1/(t.n:ℝ)) = t.m := by
    have v : (t.n:ℝ) ≠ 0 := by exact_mod_cast t.pos.ne'
    rw [span,Nat.cast_mul]; field_simp
  rw [mean,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  have w : (d:ℝ) ≤ t.m := by exact_mod_cast l.le
  rw [← Nat.cast_mul] at h
  change |(count f t.a (t.s+j*t.m) t.span : ℝ) - t.span*t.overall f| ≤
    t.span*(1/(t.n:ℝ)) at h
  rw [abs_le] at h u ⊢
  constructor <;> linarith

def cap (f : Test) := t.overall f + 2*(1/(t.n:ℝ))

theorem cap_nonneg (f : Test) : 0 ≤ t.cap f := by
  have h : 0 ≤ t.overall f := (mean_bounds ..).1
  unfold cap; positivity

theorem cap_ge (h : t.Good f) {b : ℕ} (e : b+t.span ≤ t.len) :
    mean f t.a (t.s+b) t.span ≤ t.cap f := by
  unfold cap; linarith only [(abs_le.mp (t.rolling h b e)).2]

end Sample

theorem Limit.cap_tends (L : Limit) (f : Test) :
    Tendsto (fun t => t.cap f) L.net (𝓝 (L.rate f)) := by
  simpa only [Sample.cap,mul_zero,add_zero] using (L.tends f).add (L.small_error.const_mul 2)

end
end HP3D.Profile
