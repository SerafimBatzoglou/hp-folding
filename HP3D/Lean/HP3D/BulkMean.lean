module

public import HP3D.Scenes

/-! Every bounded observable on a rooted finite sheet has a
limiting mean. Inequalities with any fixed boundary strip
removed pass to these means. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology
namespace Scene

abbrev Field := Scene → ℝ

def Fixed (f : Field) := ∃ m : ℝ, 0 ≤ m ∧ ∀ z, |f z| ≤ m
def mean (L : Limit) (f : Field) := limUnder L.net (fun t => t.measure f)
def flag (p : Scene → Prop) : Field := fun z => if p z then 1 else 0
def prob (L : Limit) (p : Scene → Prop) := mean L (flag p)

variable {f g : Field} (L : Limit)

theorem Fixed.const (c : ℝ) : Fixed (fun _ => c) := ⟨_,abs_nonneg c,fun _ => le_rfl⟩
theorem Fixed.flag (p : Scene → Prop) : Fixed (Scene.flag p) :=
  ⟨1,by norm_num,fun z => by unfold Scene.flag; split <;> norm_num⟩

theorem Fixed.add (h : Fixed f) (v : Fixed g) : Fixed (fun z => f z + g z) := by
  obtain ⟨m,r,x⟩ := h
  obtain ⟨n,t,y⟩ := v
  exact ⟨_,add_nonneg r t,fun z => (abs_add_le ..).trans (add_le_add (x z) (y z))⟩

theorem Fixed.scale (h : Fixed f) (c : ℝ) : Fixed (fun z => c*f z) := by
  obtain ⟨m,r,x⟩ := h
  exact ⟨_,mul_nonneg (abs_nonneg c) r,fun z => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (x z) (abs_nonneg _)⟩

theorem tends (h : Fixed f) : Tendsto (fun t => t.measure f) L.net (𝓝 (mean L f)) := by
  obtain ⟨m,r,x⟩ := h
  obtain ⟨u,_,d⟩ := L.converge (u:=fun t => t.measure f) (fun t => t.measure_bounds x r)
  rwa [mean,d.limUnder_eq]

theorem add (h : Fixed f) (v : Fixed g) :
    mean L (fun z => f z + g z) = mean L f + mean L g := by
  apply Tendsto.limUnder_eq
  apply ((tends L h).add (tends L v)).congr'
  filter_upwards [tendsto_atTop.mp L.grows 6] with t k
  simp only [t.measure_eq k,expect.add,sum_add_distrib,add_div]

theorem scale (h : Fixed f) (c : ℝ) : mean L (fun z => c*f z) = c*mean L f := by
  apply Tendsto.limUnder_eq
  apply ((tends L h).const_mul c).congr'
  filter_upwards [tendsto_atTop.mp L.grows 6] with t k
  simp only [t.measure_eq k,expect.mul,← mul_sum,mul_div_assoc]

theorem const (c : ℝ) : mean L (fun _ => c) = c := by
  apply Tendsto.limUnder_eq
  apply (tendsto_const_nhds (x:=c)).congr'
  filter_upwards [tendsto_atTop.mp L.grows 6] with t k
  let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
  simp [t.measure_eq k,expect.const,t.cells_card,mul_div_cancel_left₀ _ t.len_pos.ne']

theorem strip_error (t : Sample) (m : ℕ) (c : ℝ) :
    c*((6*m+4)*t.width)/t.len = (c*(6*m+4)/2)*(1/(t.n:ℝ)) := by
  have k : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
  have g : 0 < (t.width:ℝ) := by exact_mod_cast t.pos.trans_le t.width_ge
  rw [t.shape]
  push_cast; field_simp

theorem compare (h : Fixed f) (v : Fixed g) (p : ∀ᶠ z in bulk, f z ≤ g z) :
    mean L f ≤ mean L g := by
  obtain ⟨m,q⟩ := criterion.mp p
  have a := tends L h
  have b := tends L v
  obtain ⟨u,j,x⟩ := h
  obtain ⟨w,k,y⟩ := v
  have n := add_nonneg j k
  have d := b.add (L.small_error.const_mul ((u+w)*(6*m+4)/2))
  have e := le_of_tendsto_of_tendsto a d (by
    filter_upwards [tendsto_atTop.mp L.grows 6] with t l
    let : Nonempty t.Shifts := ⟨t.emptyShifts⟩
    have r (i : Ix) (i' : i ∈ t.cells) : expect (fun b => f (t.scene l b i)) ≤
        expect (fun b => g (t.scene l b i) + (u+w)*t.strip m i) := by
      apply expect.mono
      intro b
      by_cases e : inside m (t.scene l b i)
      · exact le_add_of_le_of_nonneg (q _ e) (mul_nonneg n (t.strip_nonneg ..))
      have z := mul_le_mul_of_nonneg_left (t.strip_full l b m i i' e) n
      linarith only [z,(abs_le.mp (x (t.scene l b i))).2,(abs_le.mp (y (t.scene l b i))).1]
    have s := sum_le_sum r
    simp only [expect.add,expect.const,sum_add_distrib,← mul_sum] at s
    rw [t.measure_eq l,t.measure_eq l,← strip_error,← add_div]
    exact div_le_div_of_nonneg_right (s.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (t.strip_sum _) n) _)) t.len_pos.le)
  simpa using e

theorem congr (h : Fixed f) (v : Fixed g) (p : ∀ᶠ z in bulk, f z = g z) :
    mean L f = mean L g :=
  le_antisymm (compare L h v (p.mono fun _ e => e.le))
    (compare L v h (p.mono fun _ e => e.ge))

end Scene
end
end HP3D.Profile
