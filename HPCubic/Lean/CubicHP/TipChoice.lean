module

public import CubicHP.TipRows

/-! Six positive even spacings. If the second primary spacing is
long and the first three secondary spacings sum to at least eight,
consume those three as one interval in the seventh row. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip

def choose (a b : Clock) : Row :=
  if a 2 ≤ a 1+2 then
    if b 3+4 ≤ b 4 then row1 else if b 2 ≤ b 1+2 then row2 else row3
  else if b 0+8 ≤ b 3 then row7 else if b 3+4 ≤ b 4 then row4
  else if a 1 ≤ a 0+2 then row5 else row6

def solve : Painter := fun a b => (choose a b).draw a b

def Slot (s t n c : ℕ) := s+2 ≤ t ∧ t = s+(n+c*(2*((t-s-n)/2)))

structure Gap (s t : ℕ) : Prop where
  big : s+2 ≤ t
  even : s%2 = t%2

variable {a b : Clock} {i j k s t : ℕ}

theorem Regular.step (u : Regular a k) (l : i < j) (r : j ≤ k) : Gap (a i) (a j) :=
  ⟨u.gap l r,u.parity i j (by omega) r⟩

namespace Gap
variable (u : Gap s t)
include u

theorem fix (l : t ≤ s+2) : Slot s t 2 0 := by obtain ⟨_,_⟩ := u; unfold Slot; omega
theorem short : Slot s t 2 1 := by obtain ⟨_,_⟩ := u; unfold Slot; omega
theorem long (l : s+2 < t) : Slot s t 4 1 := by obtain ⟨_,_⟩ := u; unfold Slot; omega
theorem merged (l : s+8 ≤ t) : Slot s t 8 1 := by obtain ⟨_,_⟩ := u; unfold Slot; omega
theorem two (l : ¬s+4 ≤ t) : t ≤ s+2 := by obtain ⟨_,_⟩ := u; omega

end Gap

set_option maxHeartbeats 1000000 in
theorem solve_good : Good solve := by
  intro a b u v
  have p := u.step (show 0 < 1 by decide) (by decide)
  have q := u.step (show 1 < 2 by decide) (by decide)
  have r := v.step (show 0 < 1 by decide) (by decide)
  have s := v.step (show 1 < 2 by decide) (by decide)
  have t := v.step (show 2 < 3 by decide) (by decide)
  have w := v.step (show 3 < 4 by decide) (by decide)
  have g := v.step (show 0 < 3 by decide) (by decide)
  unfold solve choose
  split_ifs with hq hw hs hg hw hp
  · exact Row.works row1_ok
      ⟨⟨p.short,q.fix hq,trivial⟩,r.short,s.short,t.short,w.long (by omega),trivial⟩ u.zero v.zero
  · exact Row.works row2_ok
      ⟨⟨p.short,q.fix hq,trivial⟩,r.short,s.fix hs,t.short,w.fix (w.two hw),trivial⟩ u.zero v.zero
  · exact Row.works row3_ok
      ⟨⟨p.short,q.fix hq,trivial⟩,r.short,s.long (by omega),t.short,w.fix (w.two hw),trivial⟩
      u.zero v.zero
  · exact Row.works row7_ok
      ⟨⟨p.short,q.long (by omega),trivial⟩,g.merged hg,w.short,trivial⟩ u.zero v.zero
  all_goals
    have := r.big
    have := s.big
    have := t.big
    have := g.even
  · exact Row.works row4_ok
      ⟨⟨p.short,q.long (by omega),trivial⟩,r.short,s.short,t.fix (by omega),w.long (by omega),trivial⟩
      u.zero v.zero
  · exact Row.works row5_ok
      ⟨⟨p.fix hp,q.long (by omega),trivial⟩,r.short,s.fix (by omega),t.short,w.fix (w.two hw),trivial⟩
      u.zero v.zero
  exact Row.works row6_ok
    ⟨⟨p.long (by omega),q.long (by omega),trivial⟩,r.fix (by omega),s.short,t.short,w.short,trivial⟩
    u.zero v.zero

end CubicHP.Ratio.Double.Tip
