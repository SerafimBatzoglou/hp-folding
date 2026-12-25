module

public import HP3D.EdgeSum

/-! A scene is one station on a realized finite sheet. The bulk
filter admits arbitrary fixed margins on both horizontal ends
and both extreme heights. It is independent of all offsets. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter

structure Scene where
  s : Slide
  a : Gaps
  r : ℕ
  fits : r+s.len ≤ a.length
  i : Ix

namespace Scene
def away (s : Slide) (i : Ix) (m : ℕ) :=
  m ≤ i.1 ∧ i.1+m < 2*s.N ∧ s.t+m ≤ i.2 ∧ i.2+(s.t+m) < s.w

def inside (m : ℕ) (z : Scene) := away z.s z.i m

theorem shrink {u m : ℕ} {z : Scene} (l : u ≤ m) (e : inside m z) : inside u z := by
  unfold inside away at *; omega

def bulk : Filter Scene where
  sets := {p | ∃ m, ∀ z, inside m z → z ∈ p}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨m,e⟩ h; exact ⟨m,fun z l => h (e z l)⟩
  inter_sets := by
    rintro _ _ ⟨m,e⟩ ⟨n,f⟩
    exact ⟨m+n,fun z h => ⟨e z (shrink (by omega) h),f z (shrink (by omega) h)⟩⟩

theorem far (m : ℕ) : ∀ᶠ z in bulk, inside m z := ⟨m,fun _ e => e⟩

theorem deep : ∀ᶠ z in bulk, z.s.deep z.i := by
  filter_upwards [far 6] with z h
  unfold inside away at h; unfold Slide.deep; omega
theorem interior : ∀ᶠ z in bulk, z.s.interior z.i := far 2

theorem criterion {p : Scene → Prop} :
    (∀ᶠ z in bulk, p z) ↔ ∃ m, ∀ z, inside m z → p z := Iff.rfl

end Scene

namespace Sample
variable (t : Sample)

def scene (h : 6 ≤ t.n) (d : t.Shifts) (i : Ix) : Scene :=
  ⟨t.sheet h d,t.a,t.s,by change t.s+2*t.width*t.n ≤ t.a.length; rw [← t.shape]; exact t.fits,i⟩

def strip (m : ℕ) (i : Ix) := rim (2*t.n) m i.1 + rim t.width (t.span+m) i.2

theorem strip_nonneg (m : ℕ) (i : Ix) : 0 ≤ t.strip m i :=
  add_nonneg (rim_nonneg ..) (rim_nonneg ..)

theorem strip_full (h : 6 ≤ t.n) (d : t.Shifts) (m : ℕ) (i : Ix) (v : i ∈ t.cells)
    (e : ¬Scene.inside m (t.scene h d i)) : 1 ≤ t.strip m i := by
  have b := mem_range.mp (mem_product.mp v).1
  by_cases f : m ≤ i.1 ∧ i.1+m < 2*t.n
  · have q : ¬(t.span+m ≤ i.2 ∧ i.2+(t.span+m) < t.width) := fun u => e ⟨f.1,f.2,u⟩
    exact le_add_of_nonneg_of_le (rim_nonneg ..)
      (rim_full q (by have := t.span_pos; omega))
  exact le_add_of_le_of_nonneg (rim_full f (by omega)) (rim_nonneg ..)

theorem strip_sum (m : ℕ) :
    (∑ i ∈ t.cells, t.strip m i) ≤ (6*m+4)*t.width := by
  simp only [cells,strip,sum_product,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum]
  have r := mul_le_mul_of_nonneg_left (rim_sum (2*t.n) m) (Nat.cast_nonneg (α:=ℝ) t.width)
  have q := mul_le_mul_of_nonneg_left (rim_sum t.width (t.span+m))
    (Nat.cast_nonneg (α:=ℝ) (2*t.n))
  have e : (t.width:ℝ) = t.n*(t.span:ℝ) := by exact_mod_cast t.width_span
  have b : (t.n:ℝ) ≤ t.width := by exact_mod_cast t.width_ge
  push_cast at r q ⊢
  linarith only [r,q,e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) m)]

def measure (f : Scene → ℝ) : ℝ :=
  if h : 6 ≤ t.n then
    (∑ i ∈ t.cells, expect fun d => f (t.scene h d i)) / t.len
  else 0

theorem measure_eq (h : 6 ≤ t.n) (f : Scene → ℝ) :
    t.measure f = (∑ i ∈ t.cells, expect fun d => f (t.scene h d i)) / t.len :=
  dite_eq_left h

theorem measure_bounds {f : Scene → ℝ} {m : ℝ} (b : ∀ z, |f z| ≤ m) (hm : 0 ≤ m) :
    t.measure f ∈ Set.Icc (-m) m := by
  unfold measure
  split
  next h =>
    let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
    have l (i : Ix) : expect (fun _ : t.Shifts => -m) ≤ expect (fun d => f (t.scene h d i)) :=
      expect.mono fun _ => (abs_le.mp (b _)).1
    have r (i : Ix) : expect (fun d => f (t.scene h d i)) ≤ expect (fun _ : t.Shifts => m) :=
      expect.mono fun _ => (abs_le.mp (b _)).2
    have x := sum_le_sum (s:=t.cells) (fun i _ => l i)
    have y := sum_le_sum (s:=t.cells) (fun i _ => r i)
    simp only [expect.const,sum_const,cells_card,nsmul_eq_mul] at x y
    exact ⟨(le_div_iff₀ t.len_pos).mpr (by rwa [mul_comm]),(div_le_iff₀ t.len_pos).mpr
      (by rwa [mul_comm m])⟩
  exact ⟨by linarith,hm⟩

end Sample
end
end HP3D.Profile
