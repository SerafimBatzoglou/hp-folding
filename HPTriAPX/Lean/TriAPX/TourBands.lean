module
public import TriAPX.FrameTour

/-! Separation within the outer and inner rows of the frame. -/
@[expose] public section
namespace TriAPX.Patch.Outline
variable (C : Outline)

def entry (z : Site) := C.lead z ∨ C.pOut z

theorem entryJoint (z : Site) (u : C.lead z) (v : C.pOut z) :
    z = (0,C.r+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  unfold lead at u
  unfold pOut at v
  omega

def over (z : Site) := C.bridge z ∨ C.aOut z

theorem overJoint (z : Site) (u : C.bridge z) (v : C.aOut z) :
    z = (C.m,C.r+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  unfold bridge at u
  unfold aOut at v
  omega

def high (z : Site) := C.entry z ∨ C.over z

theorem highJoint (z : Site) (u : C.entry z) (v : C.over z) :
    z = (C.p,C.r+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  simp only [entry,lead,pOut] at u
  simp only [over,bridge,aOut] at v
  omega

theorem highBox {z : Site} (u : C.high z) :
    -C.e ≤ z.1 ∧ z.1 ≤ C.m+C.a ∧ C.r+C.k ≤ z.2 ∧ z.2 ≤ C.r+2*C.k ∧
    (z.2 = C.r+2*C.k → z.1 = -C.e) := by
  have := C.room
  simp only [high,entry,lead,pOut,over,bridge,aOut] at u
  omega

def down (z : Site) := C.east z ∨ C.bIn z

theorem downJoint (z : Site) (u : C.east z) (v : C.bIn z) :
    z = (0,-(C.r-1)-C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  unfold east at u
  unfold bIn at v
  omega

def front (z : Site) := C.high z ∨ C.down z

theorem frontJoint (z : Site) (u : C.high z) (v : C.down z) :
    z = (C.m+C.a,C.r+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  have g := C.highBox u
  simp only [down,east,bIn] at v
  omega

def back (z : Site) := C.aIn z ∨ C.west z

theorem backJoint (z : Site) (u : C.aIn z) (v : C.west z) :
    z = (C.m,C.r-1+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  unfold aIn at u
  unfold west at v
  omega

def roof (z : Site) := C.back z ∨ C.pIn z

theorem roofJoint (z : Site) (u : C.back z) (v : C.pIn z) :
    z = (C.p,C.r-1+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  simp only [back,aIn,west] at u
  unfold pIn at v
  omega

theorem roofBox {z : Site} (u : C.roof z) :
    0 ≤ z.1 ∧ z.1 ≤ C.m+C.a ∧ C.r ≤ z.2 ∧ z.2 ≤ C.r-1+C.k ∧
    (z.1 = 0 ∨ z.1 = C.m+C.a → z.2 = C.r-1+C.k) := by
  have := C.room
  simp only [roof,back,aIn,west,pIn] at u
  omega

def inside (z : Site) := C.core z ∨ C.roof z

theorem insideJoint (z : Site) (u : C.core z) (v : C.roof z) :
    z = (C.m+C.a,C.r-1+C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  have g := C.roofBox v
  simp only [core,gauge_le] at u
  omega

def low (z : Site) := C.bOut z ∨ C.last z

theorem lowJoint (z : Site) (u : C.bOut z) (v : C.last z) :
    z = (0,-C.r-C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  unfold bOut at u
  unfold last at v
  omega

theorem lowBox {z : Site} (u : C.low z) :
    -C.b ≤ z.1 ∧ z.1 ≤ C.e ∧ -C.r-2*C.k ≤ z.2 ∧ z.2 ≤ -C.r-C.k := by
  have := C.room
  simp only [low,bOut,last] at u
  omega

def exit (z : Site) := C.far z ∨ C.low z

theorem exitJoint (z : Site) (u : C.far z) (v : C.low z) :
    z = (-C.b,-C.r-C.k) := by
  have := C.room
  simp only [Prod.ext_iff]
  have g := C.lowBox v
  unfold far at u
  omega

end TriAPX.Patch.Outline
