module

public import HP3D.TradedColumn

/-! A swap uses the paired partner's updated spare. A participating single moves into the hole left by the pair. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

variable (h : r+s.len ≤ a.length)

def remote (k i : ℕ) : Prop := (Endcap.row h k).mode (i+1) ≠ stay
def kind (k i : ℕ) := if remote h k i then Duo.farSwap else Duo.localSwap
def extra (k i : ℕ) : Pos := if remote h k i then (1,1) else (2,0)

def links (s : Slide) (k i l j : ℕ) :=
  color k = color l ∧ pathAt s k i+(0,1) = pathAt s l j

structure Can (k i : ℕ) : Prop where
  valid : k ≤ s.last
  index : i < s.size k
  band : s.band ((s.frame k).port i)
  pair : (Endcap.row h k).job i = .two .skip
  single : ∃ j < s.size (target k), target k ≤ s.last ∧ links s k i (target k) j ∧
    (Endcap.row h (target k)).job j = .one .one
  upright : (Endcap.row h k).mode (i+1) ≠ lifted
  spare : ∀ t, t ≠ center → claim h k i (pathAt s k i + extra h k i,t)
  empty : ∀ l j, color k = color l → Endcap.changes h l j →
    pathAt s k i ≠ pathAt s l j+(0,1)

def Permits (f : Flags) := ∀ k i, f k i → Can h k i
def accept (s : Slide) (f : Flags) (l j : ℕ) := ∃ k i, f k i ∧ links s k i l j
def chart (f : Flags) : Chart := fun k i =>
  if f k i then .two (kind h k i) else
  if accept s f k i then .one .replace else Endcap.chart h k i

variable {h} {f : Flags} (v : Permits h f)
include v

theorem host (e : accept s f l j) :
    l ≤ s.last ∧ j < s.size l ∧ (Endcap.row h l).job j = .one .one := by
  obtain ⟨k,i,d,c,p⟩ := e
  obtain ⟨m,b,z,⟨a,y⟩,u⟩ := (v k i d).single
  obtain ⟨rfl,rfl⟩ := inject (c.symm.trans a) (p.symm.trans y)
  exact ⟨z,b,u⟩

theorem send (d : f k i) : Endcap.chart h k i = .two .skip :=
  unchanged h (by decide) (v k i d).pair

theorem take (d : accept s f k i) : Endcap.chart h k i = .one .one :=
  unchanged h (by decide) (host v d).2.2

theorem receives (d : accept s f k i) : chart h f k i = .one .replace := by
  have b : ¬f k i := fun u => by have := (send v u).symm.trans (take v d); contradiction
  rw [chart,ite_eq_right b,ite_eq_left d]

theorem inactive : chart h f k i = .off ↔ Endcap.chart h k i = .off := by
  unfold chart
  split
  next d => simp [send v d]
  split
  next d => simp [take v d]
  rfl

theorem plans (hk : k ≤ s.last) : Plan (s.localData a r k) (chart h f k) := by
  have p := (Endcap.legal h).plans k hk
  refine ⟨mt (inactive v).mp p.first,?_,?_⟩
  · unfold chart
    split
    next d => have := (send v d).symm.trans p.last; contradiction
    split
    next d => have := (take v d).symm.trans p.last; contradiction
    exact p.last
  intro i l b
  rcases p.progress i l (mt (inactive v).mpr b) with ⟨j,e,g,m⟩|⟨j,e,r,g,m,u⟩
  · left
    by_cases d : accept s f k i
    · cases e.symm.trans (take v d)
      exact ⟨_,receives v d,g,mt (inactive v).mp m⟩
    have n : ¬f k i := fun q => by have := e.symm.trans (send v q); contradiction
    exact ⟨_,by rw [chart,ite_eq_right n,ite_eq_right d,e],g,mt (inactive v).mp m⟩
  right
  by_cases d : f k i
  · cases e.symm.trans (send v d)
    refine ⟨kind h k i,ite_eq_left d,r,?_,(inactive v).mpr m,mt (inactive v).mp u⟩
    unfold kind
    split <;> exact g
  have n : ¬accept s f k i := fun q => by have := e.symm.trans (take v q); contradiction
  exact ⟨j,by rw [chart,ite_eq_right d,ite_eq_right n,e],r,g,(inactive v).mpr m,
    mt (inactive v).mp u⟩

end Swap
end
end HP3D.Lower.Patch
