module

public import FccHP.Basis
public import FccHP.Scarcity

/-! Intersect a rich chart with a line along a competing axial
direction. The coefficients in the FCC basis are integral. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q u : Site} {T K R : ℕ}

theorem ticks_total (f : Fold w) (d p x : Site) (n : ℕ) :
    f.ticks d p x true n + f.ticks d p x false n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ticks,ticks]
    by_cases h : f.trace d p x n+p ∈ f.black <;> simp [bit,h] <;> omega

theorem ticks_hit (b : Bool) {n : ℕ} (h : n ≤ f.ticks d p x b T) :
    ∃ i ≤ T, f.ticks d p x b i = n := by
  induction T with
  | zero =>
    rw [ticks] at h
    exact ⟨0,by omega,by rw [ticks]; omega⟩
  | succ t ih =>
    by_cases e : n ≤ f.ticks d p x b t
    · obtain ⟨i,l,m⟩ := ih e
      exact ⟨i,by omega,m⟩
    · have a := f.bit_bound p (f.trace d p x t) b
      rw [ticks] at h
      exact ⟨t+1,le_rfl,by rw [ticks]; omega⟩

theorem trace_eq (f : Fold w) (d p x : Site) (n : ℕ) :
    f.trace d p x n = x + (n : ℤ) • p - (f.ticks d p x false n : ℤ) • d := by
  simp only [natCast_zsmul]
  induction n with
  | zero => rw [trace,ticks,zero_nsmul,zero_nsmul,add_zero,sub_zero]
  | succ n ih =>
    rw [trace,hop,ticks,succ_nsmul]
    by_cases h : f.trace d p x n+p ∈ f.black
    · simp only [bit,h,decide_true,Bool.true_eq_false,ite_false,ite_true,Nat.add_zero]
      rw [ih]; abel
    · simp [bit,h,succ_nsmul]
      rw [ih]; abel

theorem trace_rev (f : Fold w) (d p x : Site) (n : ℕ) :
    f.trace d (d-p) x n = x + (f.ticks d (d-p) x true n : ℤ) • d - (n : ℤ) • p := by
  rw [trace_eq,zsmul_sub]
  have e : (f.ticks d (d-p) x true n : ℤ) = n - (f.ticks d (d-p) x false n : ℤ) := by
    have eq := f.ticks_total d (d-p) x n
    omega
  rw [e,sub_zsmul]
  abel

def Join (f : Fold w) (K T : ℕ) (d x y v u : Site) :=
  ∃ s, Lane d s ∧ ∃ n ≤ T, ∃ a b : ℤ, Small K a ∧ Small (T+K) b ∧
    f.trace d s x n + a • v = y + b • u

theorem Join.reverse (h : f.Join K T d x y v u) : f.Join K T d x y v (-u) := by
  obtain ⟨s,l,n,e,a,b,m,t,r⟩ := h
  exact ⟨s,l,n,e,a,-b,m,by unfold Small at *; omega,by rw [neg_zsmul,zsmul_neg,neg_neg,r]⟩

/-- If an axial direction shares one of the normal's two indices, choose
that axial direction itself as the advancing direction. -/
theorem Rich.cross_lane (h : f.Rich K T d x) (l : Lane d u) (r : Rep d v u K (y-x)) :
    f.Join K T d x y v u := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := r
  have e : y = x + (a • d + b • v + c • u) := by rw [← eq]; abel
  unfold Small at ha hc
  by_cases sign : a ≤ 0
  · obtain ⟨n,m,k⟩ := ticks_hit false (Nat.le_trans
      (show (-a).toNat ≤ K by omega) (h u l false))
    have j : a = -(f.ticks d u x false n : ℤ) := by omega
    refine ⟨u,l,n,m,b,n-c,hb,by unfold Small; omega,?_⟩
    rw [trace_eq,e,j,neg_zsmul,sub_zsmul]
    abel
  · obtain ⟨n,m,k⟩ := ticks_hit true (Nat.le_trans
      (show a.toNat ≤ K by omega) (h _ l.reverse true))
    have j : a = (f.ticks d (d-u) x true n : ℤ) := by omega
    refine ⟨_,l.reverse,n,m,b,-(n : ℤ)-c,hb,by unfold Small; omega,?_⟩
    rw [trace_rev,e,j,sub_zsmul,neg_zsmul]
    abel

/-- The case of disjoint normal pairs needs just a row number. -/
theorem cross_normal (f : Fold w) (l : Lane d p) (r : Rep d v p K (y-x)) (le : K ≤ T) :
    f.Join K T d x y v d := by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := r
  have e : y = x + (a • d + b • v + c • p) := by rw [← eq]; abel
  unfold Small at ha hc
  by_cases sign : 0 ≤ c
  · let n := c.toNat
    have m : (n : ℤ) = c := Int.toNat_of_nonneg sign
    have j := f.ticks_total d p x n
    refine ⟨p,l,n,by omega,b,-(f.ticks d p x false n : ℤ)-a,hb,by unfold Small; omega,?_⟩
    rw [trace_eq,e,m,sub_zsmul,neg_zsmul]
    abel
  · let n := (-c).toNat
    have m : (n : ℤ) = -c := Int.toNat_of_nonneg (by omega)
    have j := f.ticks_total d (d-p) x n
    refine ⟨_,l.reverse,n,by omega,b,(f.ticks d (d-p) x true n : ℤ)-a,hb,by unfold Small; omega,?_⟩
    rw [trace_rev,e,m,sub_zsmul,neg_zsmul]
    abel

theorem Rich.cross (h : f.Rich (6*R) T d x) (b : Frame d v p q) (k : u ∈ dirs)
    (hx : OnFCC x) (hy : OnFCC y) (near : y ∈ box R x) (le : 6*R ≤ T) :
    u = v ∨ u = -v ∨ f.Join (6*R) T d x y v u := by
  have l : Lane d p := ⟨b.normal,b.up,b.shifted⟩
  have j := cross_normal f l (b.basis l hx hy near) le
  rcases b.axial_cases k with rfl|rfl|rfl|rfl|a|a
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr j)
  · exact .inr (.inr j.reverse)
  · exact .inr (.inr (h.cross_lane a (b.basis a hx hy near)))
  · have t := (h.cross_lane a (b.basis a hx hy near)).reverse
    rw [neg_neg] at t
    exact .inr (.inr t)

end FccHP.Fold
