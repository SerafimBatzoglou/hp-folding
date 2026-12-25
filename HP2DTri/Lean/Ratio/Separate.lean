module
public import Ratio.Reversal

/-! A cheap sufficient test that two infinite ray reservations cannot
meet. A zero direction represents a single site. -/
@[expose] public section
namespace Ratio

structure Beam where
  a : Site
  d : Site

namespace Beam

def covers (u : Beam) (x : Site) := Ray u.a u.d x

def axis (a d b e : ℤ) : Bool :=
  (a < b && d ≤ 0 && 0 ≤ e) || (b < a && e ≤ 0 && 0 ≤ d)

def apart (u v : Beam) : Bool :=
  axis u.a.1 u.d.1 v.a.1 v.d.1 ||
  axis u.a.2 u.d.2 v.a.2 v.d.2 ||
  axis (u.a.1-u.a.2) (u.d.1-u.d.2) (v.a.1-v.a.2) (v.d.1-v.d.2)

theorem axis_ne {a d b e : ℤ} (m n : ℕ) (h : axis a d b e) :
    a + (m:ℤ)*d ≠ b + (n:ℤ)*e := by
  simp only [axis,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨_,hd⟩,he⟩|⟨⟨_,he⟩,hd⟩
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hd
    have := Int.mul_nonneg (Int.natCast_nonneg n) he
    omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) he
    have := Int.mul_nonneg (Int.natCast_nonneg m) hd
    omega

theorem apart_sound {u v : Beam} (h : u.apart v) {x : Site}
    (hu : u.covers x) (hv : v.covers x) : False := by
  obtain ⟨m,a⟩ := hu
  obtain ⟨n,b⟩ := hv
  have eq := a.symm.trans b
  have e := congrArg Prod.fst eq
  have f := congrArg Prod.snd eq
  simp at e f
  simp only [apart,Bool.or_eq_true] at h
  rcases h with h|h
  · rcases h with h|h
    · exact axis_ne m n h e
    · exact axis_ne m n h f
  · apply axis_ne m n h
    rw [mul_sub,mul_sub]
    omega

def point (x : Site) : Beam := ⟨x,0⟩

theorem covers_point {x y : Site} : (point x).covers y ↔ y = x := by
  simp [covers,point,Ray]

def slide (p : Site) (u : Beam) : Beam := ⟨u.a-p,u.d⟩

theorem shifted {u : Beam} {x : Site} (h : u.covers x) (p : Site) :
    (u.slide p).covers (x-p) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n,by simp only [slide]; abel⟩

end Beam

abbrev Beams := List Beam
def occupied (bs : Beams) (x : Site) : Prop := ∃ u ∈ bs, u.covers x
def disjoint (bs cs : Beams) : Bool := bs.all fun u => cs.all fun v => u.apart v

theorem disjoint_sound {bs cs : Beams} {x : Site} (h : disjoint bs cs)
    (b : occupied bs x) (c : occupied cs x) : False := by
  obtain ⟨u,hu,m⟩ := b
  obtain ⟨v,hv,n⟩ := c
  exact Beam.apart_sound (List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv) m n

theorem occupied_shift {bs : Beams} {x : Site}
    (h : occupied bs x) (p : Site) :
    occupied (bs.map (Beam.slide p)) (x-p) := by
  obtain ⟨u,hu,m⟩ := h
  exact ⟨_,List.mem_map_of_mem hu,Beam.shifted m p⟩

end Ratio
