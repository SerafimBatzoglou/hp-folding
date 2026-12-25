module
public import TriAPX.TimedLeg

/-! Thirteen consecutive regions. Keep the geometric separation
argument independent of the catalogue sizes and the clock formulas. -/
@[expose] public section
namespace TriAPX.Patch

structure Outline where
  r : ℤ
  k : ℤ
  m : ℤ
  e : ℤ
  a : ℤ
  b : ℤ
  p : ℤ
  room : 10 ≤ k ∧ k+20 < m ∧ 2*m ≤ r ∧ 0 < e ∧ e+1 < k ∧
    0 < a ∧ a+10 < k ∧ 0 < b ∧ b+10 < k ∧ 0 < p ∧ p+10 < k

namespace Outline
variable (C : Outline) (z : Site)

def lead := (z.1 = -C.e ∧ C.r+C.k ≤ z.2 ∧ z.2 ≤ C.r+2*C.k) ∨
  (-C.e ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = C.r+C.k)

def pOut := 0 ≤ z.1 ∧ z.1 ≤ C.p ∧ C.r+C.k ≤ z.2 ∧ z.2 ≤ C.r+C.k+1 ∧
  (z.1 = 0 → z.2 = C.r+C.k)

def bridge := C.p ≤ z.1 ∧ z.1 ≤ C.m ∧ z.2 = C.r+C.k

def aOut := C.m ≤ z.1 ∧ z.1 ≤ C.m+C.a ∧ C.r+C.k ≤ z.2 ∧ z.2 ≤ C.r+C.k+1 ∧
  (z.1 = C.m → z.2 = C.r+C.k)

def east :=
  (C.m+C.a ≤ z.1 ∧ z.1 ≤ C.r ∧ C.r ≤ z.2 ∧ z.2 ≤ C.r+C.k ∧
    (z.1 < C.m+(C.a+10) → z.2 = C.r+C.k)) ∨
  (z.1 = C.r ∧ 0 ≤ z.2 ∧ z.2 ≤ C.r) ∨
  (0 ≤ z.1 ∧ z.1 ≤ C.r ∧ z.2 = z.1-C.r) ∨
  (z.1 = 0 ∧ -(C.r-1)-C.k ≤ z.2 ∧ z.2 ≤ -C.r)

def bIn := -C.b ≤ z.1 ∧ z.1 ≤ 0 ∧ -(C.r-1)-C.k ≤ z.2 ∧ z.2 ≤ -(C.r-1)-C.k+1 ∧
  (z.1 = -C.b ∨ z.1 = 0 → z.2 = -(C.r-1)-C.k)

def core := (z.1 = -C.b ∧ -(C.r-1)-C.k ≤ z.2 ∧ z.2 ≤ -(C.r-1)) ∨
  gauge z ≤ C.r-1 ∨
  (z.1 = C.m+C.a ∧ C.r-1 ≤ z.2 ∧ z.2 ≤ C.r-1+C.k)

def aIn := C.m ≤ z.1 ∧ z.1 ≤ C.m+C.a ∧ C.r-2+C.k ≤ z.2 ∧ z.2 ≤ C.r-1+C.k ∧
  (z.1 = C.m ∨ z.1 = C.m+C.a → z.2 = C.r-1+C.k)

def west := C.p ≤ z.1 ∧ z.1 ≤ C.m ∧ C.r ≤ z.2 ∧ z.2 ≤ C.r-1+C.k ∧
  (z.1 = C.p → z.2 = C.r-1+C.k)

def pIn := 0 ≤ z.1 ∧ z.1 ≤ C.p ∧ C.r-2+C.k ≤ z.2 ∧ z.2 ≤ C.r-1+C.k ∧
  (z.1 = 0 ∨ z.1 = C.p → z.2 = C.r-1+C.k)

def far := (z.1 = 0 ∧ C.r ≤ z.2 ∧ z.2 ≤ C.r-1+C.k) ∨
  (-C.r ≤ z.1 ∧ z.1 ≤ 0 ∧ z.2 = z.1+C.r) ∨
  (z.1 = -C.r ∧ -C.r ≤ z.2 ∧ z.2 ≤ 0) ∨
  (-C.r ≤ z.1 ∧ z.1 ≤ -(C.b+10) ∧ z.2 = -C.r) ∨
  (z.1 = -(C.b+10) ∧ -C.r-C.k ≤ z.2 ∧ z.2 ≤ -C.r) ∨
  (-(C.b+10) ≤ z.1 ∧ z.1 ≤ -C.b ∧ z.2 = -C.r-C.k)

def bOut := -C.b ≤ z.1 ∧ z.1 ≤ 0 ∧ -C.r-C.k-1 ≤ z.2 ∧ z.2 ≤ -C.r-C.k ∧
  (z.1 = 0 → z.2 = -C.r-C.k)

def last := (0 ≤ z.1 ∧ z.1 ≤ C.e ∧ z.2 = -C.r-C.k) ∨
  (z.1 = C.e ∧ -C.r-2*C.k ≤ z.2 ∧ z.2 ≤ -C.r-C.k)

end Outline

structure Tour {k : ℕ} (C : Outline) (M : Schedule k) where
  lead : Leg 0 M.p (-C.e,C.r+2*C.k) (0,C.r+C.k) C.lead
  pOut : Leg M.p (M.finish 2 false) (0,C.r+C.k) (C.p,C.r+C.k) C.pOut
  bridge : Leg (M.finish 2 false) M.a (C.p,C.r+C.k) (C.m,C.r+C.k) C.bridge
  aOut : Leg M.a (M.finish 0 false) (C.m,C.r+C.k) (C.m+C.a,C.r+C.k) C.aOut
  east : Leg (M.finish 0 false) M.b (C.m+C.a,C.r+C.k) (0,-(C.r-1)-C.k) C.east
  bIn : Leg M.b (M.finish 1 false) (0,-(C.r-1)-C.k) (-C.b,-(C.r-1)-C.k) C.bIn
  core : Leg (M.finish 1 false) M.ar (-C.b,-(C.r-1)-C.k) (C.m+C.a,C.r-1+C.k) C.core
  aIn : Leg M.ar (M.finish 0 true) (C.m+C.a,C.r-1+C.k) (C.m,C.r-1+C.k) C.aIn
  west : Leg (M.finish 0 true) M.pr (C.m,C.r-1+C.k) (C.p,C.r-1+C.k) C.west
  pIn : Leg M.pr (M.finish 2 true) (C.p,C.r-1+C.k) (0,C.r-1+C.k) C.pIn
  far : Leg (M.finish 2 true) M.br (0,C.r-1+C.k) (-C.b,-C.r-C.k) C.far
  bOut : Leg M.br (M.finish 1 true) (-C.b,-C.r-C.k) (0,-C.r-C.k) C.bOut
  last : Leg (M.finish 1 true) M.s (0,-C.r-C.k) (C.e,-C.r-2*C.k) C.last

end TriAPX.Patch
