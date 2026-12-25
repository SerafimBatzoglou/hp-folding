module
public import TriAPX.Passage

/-! Section 7 on integer observations of a row. In lattice units
the delay is multiplied by 100000. The error τ then contributes M. -/
@[expose] public section
namespace TriAPX
open Finset

structure Tick where
  t : ℤ
  z : Site
  deriving DecidableEq

structure Transit (M m : ℤ) where
  ticks : Finset Tick
  a : Tick
  b : Tick
  start : a ∈ ticks
  finish : b ∈ ticks
  zero : a.t = 0
  time : ∀ x ∈ ticks, 0 ≤ x.t ∧ x.t ≤ b.t
  speed : ∀ x ∈ ticks, ∀ y ∈ ticks, gauge (y.z-x.z) ≤ |y.t-x.t|
  scale : 0 < m ∧ 10^6*m ≤ M
  high : -m ≤ 1000*a.z.2
  limit : 100000*(b.t - (b.z.1-a.z.1) - 2*M) ≤ 400001*M

namespace Transit
variable {M m : ℤ} (R : Transit M m) {x y : Tick} {s u : ℤ}

def delay (x : Tick) := 100000*(x.t - (x.z.1-R.a.z.1) - 2*M)

def Short := R.delay R.b ≤ M

def timed (x : Tick) (s u : ℤ) :=
  |100000*(x.t-(s-R.a.z.1)-2*M)-u| ≤ M

theorem grow (hx : x ∈ R.ticks) (hy : y ∈ R.ticks) (le : x.t ≤ y.t) :
    R.delay x ≤ R.delay y ∧ 100000*(x.z.2-y.z.2) ≤ R.delay y - R.delay x := by
  have d := R.speed x hx y hy
  rw [abs_of_nonneg (by omega : 0 ≤ y.t-x.t)] at d
  have := gauge_le.mp d
  simp only [Prod.fst_sub,Prod.snd_sub,delay] at this ⊢
  omega

theorem ends (hx : x ∈ R.ticks) :
    -200000*M ≤ R.delay x ∧ R.delay x ≤ R.delay R.b := by
  obtain ⟨l,r⟩ := R.time x hx
  have g := (R.grow R.start hx (R.zero.le.trans l)).1
  rw [delay,R.zero] at g
  exact ⟨by omega,(R.grow hx R.finish r).1⟩

theorem pass (hx : x ∈ R.ticks) (low : Passage M m s x.z) :
    -400*m ≤ R.delay x ∧
    100000*(s-R.a.z.1)-200000*M ≤ 100000*x.t ∧
    100000*x.t ≤ 100000*(s-R.a.z.1)+800001*M := by
  have a := (R.grow R.start hx (R.zero.le.trans (R.time x hx).1)).2
  have b := R.ends hx
  have c := R.limit
  have d := R.high
  simp only [delay,R.zero,Passage,abs_le] at a b low ⊢
  omega

theorem early (hx : x ∈ R.ticks) {l : ℤ} (low : Passage M m l x.z)
    (sep : l+40*M ≤ s) (ht : R.timed y s u) (small : -500000*M ≤ u) : x.t < y.t := by
  have := (R.pass hx low).2.2
  have := R.scale
  rw [timed,abs_le] at ht
  omega

theorem late (hy : y ∈ R.ticks) {r : ℤ} (low : Passage M m r y.z)
    (sep : s+40*M ≤ r) (ht : R.timed x s u) (small : u ≤ 500000*M) : x.t < y.t := by
  have := (R.pass hy low).2.1
  have := R.scale
  rw [timed,abs_le] at ht
  omega

end Transit
end TriAPX
