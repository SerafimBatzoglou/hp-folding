module
public import TriAPX.TourBands

/-! The sweep fits strictly inside both long sides, except for
its two thin vertical leads. The exterior ports are also clear. -/
@[expose] public section
namespace TriAPX.Patch.Outline
variable (C : Outline)

def initial (z : Site) := C.front z ∨ C.inside z

theorem initialJoint (z : Site) (u : C.front z) (v : C.inside z) :
    z = (-C.b,-(C.r-1)-C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  rcases u with h|h
  · have g := C.highBox h
    rcases v with v|v
    · simp only [core,gauge_le] at v
      omega
    have := C.roofBox v
    omega
  simp only [down,east,bIn] at h
  rcases v with v|v
  · simp only [core,gauge_le] at v
    omega
  have := C.roofBox v
  omega

theorem beforeExit {z : Site} (u : C.initial z) :
    -C.r < z.1 ∧ -C.r-C.k < z.2 ∧
    (z.1 < 0 → C.r+C.k ≤ z.2 ∨ z.2-z.1 < C.r) ∧
    (z.1 < -C.b → -C.r < z.2) ∧
    (z.1 = 0 → C.r ≤ z.2 → z.2 < C.r+C.k → z.2 = C.r-1+C.k) := by
  have := C.room
  rcases u with (h|h)|h|h
  · have := C.highBox h
    omega
  · simp only [down,east,bIn] at h
    omega
  · simp only [core,gauge_le] at h
    omega
  have := C.roofBox h
  omega

def all (z : Site) := C.initial z ∨ C.exit z

theorem allJoint (z : Site) (u : C.initial z) (v : C.exit z) :
    z = (0,C.r-1+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  have g := C.beforeExit u
  rcases v with h|h
  · unfold far at h
    omega
  have := C.lowBox h
  omega

theorem clearance {z : Site} (m : C.all z) :
    -C.r-2*C.k ≤ z.2 ∧ z.2 ≤ C.r+2*C.k ∧ z.2-z.1 ≤ C.r+2*C.k+C.e ∧
    (z.2 = C.r+2*C.k → z.1 = -C.e) := by
  have := C.room
  rcases m with ((h|h)|h|h)|h|h
  · have := C.highBox h
    omega
  · simp only [down,east,bIn] at h
    omega
  · simp only [core,gauge_le] at h
    omega
  · have := C.roofBox h
    omega
  · unfold far at h
    omega
  have := C.lowBox h
  omega

end TriAPX.Patch.Outline
