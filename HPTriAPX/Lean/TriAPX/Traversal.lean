module
public import TriAPX.Phase

/-! Equal-time comparison at every lattice vertex, with arbitrary
start and either sense of travel. The ideal clock is periodic, while
the actual and ideal perimeters can differ. -/
@[expose] public section
namespace TriAPX

def Circuit.atTime (C : Circuit) (x : ℤ) : Site :=
  C.p ((x % C.len).toNat)

theorem Circuit.at_index (C : Circuit) {n : ℕ} (hn : n < C.len) :
    C.atTime n = C.p n := by
  rw [Circuit.atTime,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem ideal_distance {v : Site} (step : v ∈ dirs) (o : Site) {a b r : ℤ}
    (e : near a b r) :
    gauge (o + scaleSite a v - (o + scaleSite b v)) ≤ r := by
  rw [gauge_le]
  unfold near at e
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at step
  rcases step with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [scaleSite] <;> omega

theorem lifted (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    {n : ℕ} (hn : n < C.len) :
    gauge (C.p n - W.clock (W.liftTime n - W.time 0)) ≤ 5642*d := by
  obtain ⟨i,t,e,t₀,t₁,p,q⟩ := W.locate hn
  have u := W.track s per i _ _ p q
  obtain ⟨_,ed,dr⟩ := s.sizes
  have pos := s.positive
  have hr : 0 < R := by omega
  have len := W.upper hr.le per i
  let b := min t R
  have eq : W.clock (i.val*R+b) = W.ideal i b := by
    rw [W.clock_on hr _ (by unfold b; omega) (by unfold b; omega),slot_cast]
  have v : gauge (C.p n - W.ideal i b) ≤ 1441*d := by
    rcases le_total t R with l|l
    · rw [show b = t from min_eq_left l]
      exact u
    rw [show b = R from min_eq_right l,W.ideal_end]
    have near : gauge (C.p (W.time (i+1)) - W.start (i+1)) ≤ 120*d := W.point _
    have := gauge_triangle (C.p n) (C.p (W.time (i+1))) (W.start (i+1))
    omega
  have diff := W.phase s per i
  have w : gauge (W.clock (i.val*R+b) - W.clock (W.liftTime n - W.time 0)) ≤ 3000*d+1201*d := by
    apply W.clock_close s per
    unfold near at diff ⊢
    unfold b
    omega
  rw [eq] at w
  have := gauge_triangle (C.p n) (W.ideal i b) (W.clock (W.liftTime n-W.time 0))
  omega

theorem one_lap (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (low : 6*R-4*E < (C.len : ℤ)) (x : ℤ) :
    gauge (W.clock (x + C.len) - W.clock x) ≤ 4*d := by
  have := s.sizes
  have t := W.clock_close s per (x := x+C.len) (y := x+6*R) (r := 4*d)
    (by unfold near; omega)
  rw [W.closed_clock (by omega)] at t
  exact t

theorem index_clock (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (low : 6*R-4*E < (C.len : ℤ)) {n : ℕ} (hn : n < C.len) :
    gauge (C.p n - W.clock ((n : ℤ)-W.time 0)) ≤ 5646*d := by
  have h := W.lifted s per hn
  unfold liftTime at h
  have := s.positive
  split at h
  · rw [add_sub_right_comm] at h
    have y := W.one_lap s per low ((n : ℤ)-W.time 0)
    have := gauge_triangle (C.p n) (W.clock ((n : ℤ)-W.time 0+C.len))
      (W.clock ((n : ℤ)-W.time 0))
    omega
  omega

theorem time_clock (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (low : 6*R-4*E < (C.len : ℤ)) {x : ℤ}
    (start : -(C.len : ℤ) ≤ x) (stop : x < 2*(C.len : ℤ)) :
    gauge (C.atTime x - W.clock (x-W.time 0)) ≤ 5650*d := by
  have hp := C.pos
  have L : 0 < (C.len : ℤ) := by omega
  let n := (x % C.len).toNat
  have pick : n < C.len := by
    have := Int.emod_lt_of_pos x L
    unfold n
    omega
  have a := W.index_clock s per low pick
  have small := s.positive
  change gauge (C.p n - W.clock (x-W.time 0)) ≤ _
  have t := gauge_triangle (C.p n) (W.clock ((n : ℤ)-W.time 0)) (W.clock (x-W.time 0))
  have eq : (n : ℤ) = x % C.len := Int.toNat_of_nonneg (Int.emod_nonneg _ L.ne')
  by_cases neg : x < 0
  · have z : (n : ℤ) = x+C.len := by
      rw [eq,← Int.emod_eq_of_lt (a := x+C.len) (b := (C.len : ℤ)) (by omega) (by omega)]
      simp
    rw [z,add_sub_right_comm] at a t
    have := W.one_lap s per low (x-W.time 0)
    omega
  by_cases big : (C.len : ℤ) ≤ x
  · have z : (n : ℤ) = x-C.len := by
      rw [eq,← Int.emod_eq_of_lt (a := x-C.len) (b := (C.len : ℤ)) (by omega) (by omega)]
      simp
    have y := W.one_lap s per low ((n : ℤ)-W.time 0)
    rw [show (n : ℤ)-W.time 0+C.len = x-W.time 0 by omega,gauge_flip] at y
    omega
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at eq
  rw [eq] at a
  omega

end Stops
end TriAPX

namespace TriAPX.Circuit

/-- Section 3, simultaneous containment and tracking at every integer
time. Negative elapsed times follow the same walk backwards. -/
theorem traverse (C : Circuit) {E R d : ℤ} (s : Scale E R d)
    (per : (C.len : ℤ) ≤ 6*R+E) (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) :
    ball (C.center R) (R-10000*d) ⊆ C.disk ∧
    C.disk ⊆ ball (C.center R) (R+16*d) ∧
    ∃ W : Stops C R d,
      ((∀ i, W.dir (i+1) = W.dir i + 1) ∨ (∀ i, W.dir i = W.dir (i+1) + 1)) ∧
      (∀ i, R-240*d ≤ W.gap i ∧ W.gap i ≤ R+E+1200*d) ∧
      (∀ x : ℤ, Adj (W.clock x) (W.clock (x+1))) ∧
      (∀ x : ℤ, W.clock (x+6*R) = W.clock x) ∧
      ∀ start : ℕ, start < C.len → ∃ phase : ℤ, ∀ t : ℤ, -(C.len : ℤ) ≤ t → t ≤ C.len →
        gauge (C.atTime (start+t) - W.clock (phase+t)) ≤ 5650*d := by
  obtain ⟨inner,outer,W,orient,gaps⟩ := C.shape s per mass
  have lower := ((C.dense per mass).low s).trans_le (C.perimeter C.tight)
  have := s.sizes
  refine ⟨inner,outer,W,orient,gaps,W.clock_step s per,W.closed_clock (by omega),?_⟩
  intro start hs
  refine ⟨(start : ℤ) - W.time 0,?_⟩
  intro t low hi
  rw [sub_add_eq_add_sub]
  exact W.time_clock s per lower (by omega) (by omega)

end TriAPX.Circuit
