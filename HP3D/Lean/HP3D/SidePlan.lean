module

public import HP3D.RelayVerified

/-! A side route moves a middle H to an adjacent row, possibly putting a single P into the vacated station. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

def nearRay (s : Slide) (k i : ℕ) (q : Token) :=
  q.2 ≠ center ∧ (q.1 = pathAt s k i+(0,-1) ∨ q.1 = pathAt s k i+(1,-1))

def accept (s : Slide) (b : Chart) (f : Flags) (l j : ℕ) :=
  b l j = .one .one ∧ ∃ k i, f k i ∧ color k = color l ∧ pathAt s l j = pathAt s k i+(1,-1)

structure Can (s : Slide) (b : Chart) (k i : ℕ) : Prop where
  valid : k ≤ s.last
  index : i < s.size k
  band : s.band ((s.frame k).port i)
  pair : b k i = .two .skip ∨ b k i = .two .save
  room : ∀ t, nearRay s k i t → Allowed s k t
  column : ∀ l ≤ s.last, color k = color l → ∀ j ≤ s.size l, ∀ t, nearRay s k i t →
    (b l j).has (pathAt s l j) t →
      b l j = .one .one ∧ pathAt s l j = pathAt s k i+(1,-1) ∧ t = (pathAt s l j,Tier.base)
  bare : ∀ l ≤ s.last, color k = color l → ∀ j ≤ s.size l,
    (b l j).has (pathAt s l j) (pathAt s k i,center) → k = l ∧ i = j

def Permits (s : Slide) (b : Chart) (f : Flags) := ∀ k i, f k i → Can s b k i

def chart (s : Slide) (b : Chart) (f : Flags) : Chart := fun k i =>
  if f k i then .two .near else if accept s b f k i then .one .vacant else b k i


variable (v : Permits s b f)
include v

theorem sends (d : f k i) : b k i ≠ .one .one := by
  rcases (v k i d).pair with h|h <;> simp [h]

theorem receives (d : accept s b f k i) : chart s b f k i = .one .vacant := by
  have g : ¬f k i := fun t => sends v t d.1
  rw [chart,ite_eq_right g,ite_eq_left d]

theorem inactive : chart s b f k i = .off ↔ b k i = .off := by
  unfold chart
  split
  next e => rcases (v k i e).pair with h|h <;> simp [h]
  split
  next h => simp [h.1]
  rfl

theorem plans (p : Plan a (b k)) : Plan a (chart s b f k) := by
  refine ⟨mt (inactive v).mp p.first,?_,?_⟩
  · have n : ¬f k a.length := by
      intro t
      rcases (v _ _ t).pair with h|h <;> rw [p.last] at h <;> contradiction
    have d : ¬accept s b f k a.length := fun h => by have := p.last.symm.trans h.1; contradiction
    rw [chart,ite_eq_right n,ite_eq_right d,p.last]
  intro i l x
  rcases p.progress i l (mt (inactive v).mpr x) with ⟨j,e,g,m⟩|⟨j,e,r,g,m,u⟩
  · left
    by_cases d : accept s b f k i
    · cases e.symm.trans d.1
      exact ⟨_,receives v d,g,mt (inactive v).mp m⟩
    have n : ¬f k i := by
      intro h
      rcases (v k i h).pair with y|y <;> rw [e] at y <;> contradiction
    exact ⟨_,by rw [chart,ite_eq_right n,ite_eq_right d,e],g,mt (inactive v).mp m⟩
  right
  by_cases d : f k i
  · refine ⟨.near,ite_eq_left d,r,?_,(inactive v).mpr m,mt (inactive v).mp u⟩
    rcases (v k i d).pair with y|y <;> cases e.symm.trans y <;>
      simp only [Duo.accepts] at g ⊢ <;> omega
  have n : ¬accept s b f k i := fun t => by have := e.symm.trans t.1; contradiction
  exact ⟨j,by rw [chart,ite_eq_right d,ite_eq_right n,e],r,g,(inactive v).mpr m,
    mt (inactive v).mp u⟩

end Flank
end
end HP3D.Lower.Patch
