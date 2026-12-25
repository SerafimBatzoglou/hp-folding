module
public import TriAPX.Transit

/-! One timed test at a working column, together with its next
auxiliary passage. No ordering in time is assumed. -/
@[expose] public section
namespace TriAPX
open Finset

theorem Gate.hit {X : Finset Site} {o t z : Site} {M m s : ℤ}
    (g : Gate X o M m s) (size : 0 < m ∧ 10^6*m ≤ M)
    (left : -99201*M ≤ 100000*(t.1-o.1)) (right : 100000*(t.1-o.1) ≤ -799*M)
    (height : 100000*(t.2+2*M) ≤ 17000*M+300*m)
    (high : -2*M+m < z.2) (nearby : gauge (z-t) < 3*m) : z ∈ X := by
  have h := g.vertical
  rw [abs_eq_max_neg] at h
  have near := gauge_le.mp nearby.le
  simp only [Prod.fst_sub,Prod.snd_sub] at near
  apply g.inner
  simp only [gauge,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg]
  omega

structure Trial {M m : ℤ} (R : Transit M m) where
  s : ℤ
  o : Site
  gateSites : Finset Site
  gate : Gate gateSites o M m s
  testSites : Finset Site
  center : Site
  entry : Tick
  atTest : entry ∈ R.ticks
  test : TestDisk testSites center entry.z M m
  clear : Disjoint testSites gateSites
  post : ℤ
  exit : Tick
  atExit : exit ∈ R.ticks
  low : Passage M m post exit.z
  gap : s + 40*M ≤ post

namespace Trial
variable {M m : ℤ} {R : Transit M m} (T V : Trial R) {u l h : ℤ}

def ahead := T.post + 40*M ≤ V.s

def lead := ∃ y ∈ R.ticks, ∃ a, Passage M m a y.z ∧ a+40*M ≤ T.s

def schedule (u : ℤ) := -500000*M ≤ u ∧ u ≤ 500000*M ∧ R.timed T.entry T.s u

def gamma := 100000*(T.o.1-T.s)

theorem next (sep : T.ahead V) (time : V.schedule u) :
    R.delay T.exit ≤ R.delay V.entry :=
  (R.grow T.atExit V.atTest (R.early T.atExit T.low sep time.2.2 time.1).le).1

theorem initial (start : T.lead) (time : T.schedule u) : -400*m ≤ R.delay T.entry := by
  obtain ⟨y,hy,a,p,sep⟩ := start
  have lt := R.early hy p sep time.2.2 time.1
  exact (R.pass hy p).1.trans (R.grow hy T.atTest lt.le).1

/-- The wider x interval includes the short-row threshold case. -/
theorem force (time : T.schedule u)
    (width : h-l ≤ 17000*M) (left : -99200*M ≤ u-h-T.gamma)
    (right : u-l-T.gamma ≤ -800*M) (entry : l ≤ R.delay T.entry) :
    h < R.delay T.exit := by
  by_contra! small
  have ord := R.late T.atExit T.low T.gap time.2.2 time.2.1
  obtain ⟨mono,drop⟩ := R.grow T.atTest T.atExit ord.le
  obtain ⟨z,mem,high,near⟩ := T.test.witness
  have timed := time.2.2
  have bottom := T.low.2
  rw [Transit.timed,abs_le] at timed
  unfold gamma at left right
  apply disjoint_left.mp T.clear mem
  apply T.gate.hit R.scale _ _ _ high near
  all_goals unfold Transit.delay at entry small mono drop; omega

end Trial
end TriAPX
