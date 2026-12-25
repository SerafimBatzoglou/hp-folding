module

public import HP3D.DepthWithin

/-! Subtract the in-row price from the certified integer price. The balance is a linear function of six column counts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {k : ℕ}

def adjustment (w : Choice) : ℤ :=
  1 - 8*(w.q:ℤ) + ((w.q-1:ℕ):ℤ) - 11*w.e + ((2*w.e-3:ℕ):ℤ) +
    ((2*w.a-1:ℕ):ℤ) + (if w.q=w.n then 1 else 0) - (if w.q=0 then 1 else 0) +
    w.a + w.c

theorem Block.basic (b : Block k) :
    (10*(k:ℤ)-3)*b.n + 2*adjustment b.toChoice =
    2*b.net + (6*(k:ℤ)+1)*b.n + 2*((b.a:ℤ)+b.c)-10*b.q-12*b.e-4*min b.e 2 := by
  have e : (b.count:ℤ) = k*(b.n:ℤ)+b.a+b.c-b.q-b.e := by
    have := b.ok.consume
    have := b.ok.wide
    rw [mul_comm,← Nat.cast_mul]
    unfold count
    unfold Choice.used at *
    omega
  have := b.ok.cut
  have := b.ok.wide
  rw [net,e]
  unfold adjustment charge
  rw [sub_mul,add_mul,mul_assoc,mul_assoc]
  split_ifs <;> omega

noncomputable section
namespace Key

def lam (t : Key) := (t.l:ℝ)/64
def μ (t : Key) := (t.p:ℝ)/64
def ν (t : Key) := (t.s:ℝ)/64
def ξ (t : Key) := (t.v:ℝ)/64

def bonus (t : Key) (N Q H A B : ℝ) :=
  2*t.lam*(Q-H/4)+15/8*t.μ*H+2*t.ν*A+3*t.ξ*B -
    N/2*(t.lam^2+15/16*t.μ^2+t.ν^2+3/2*t.ξ^2)

def across (t : Key) (N Q H E A B : ℝ) :=
  (3*(t.k:ℝ)+1/2)*N+H-5*Q-6*E-2*A + t.bonus N Q H A B

end Key

def owed (t : Key) (b : Block t.k) :=
  t.across b.n b.q ((b.a:ℝ)+b.c) b.e (min b.e 2) (min 2 (b.e-2:ℕ))

theorem price_eq {t : Key} (h : t ∈ keys) (b : Block t.k) :
    (credit t b.toChoice:ℝ)/131072 = (b.net:ℝ)+owed t b := by
  have p := (Key.data h).1
  have r := (Key.data h).2.2.2.1
  have e := congrArg (Int.cast (R:=ℝ)) b.basic
  push_cast at e
  change (((t.slope:ℤ)*b.n + 131072*adjustment b.toChoice +
    1024*t.l*(4*(b.q:ℤ)-b.a-b.c) + 3840*t.p*((b.a:ℤ)+b.c) +
    4096*t.s*min b.e 2 + 6144*t.v*min 2 (b.e-2:ℕ) : ℤ):ℝ)/131072 = _
  unfold Key.slope
  rw [Nat.cast_sub r.le]
  unfold owed Key.across Key.bonus Key.penalty Key.lam Key.μ Key.ν Key.ξ
  push_cast [Nat.cast_sub (by omega : 3 ≤ 10*t.k)]
  linarith only [e]

end

end HP3D.Profile.Runs.Depth
