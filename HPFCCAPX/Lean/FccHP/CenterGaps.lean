module

public import FccHP.Transition

/-! Throughs and deleted pairs at sections of HHH centers. All
claims concern joins read from the word at the indicated indices. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T : ℕ} {L : Alphabet q k M}
  {x y X v : Site} {a : Tag q} {i j r s : ℤ}

def TurnsBetween (f : Fold w) (L : Alphabet q k M) (v x : Site) (a : Tag q) (i j : ℤ) :=
  ∀ b : ℤ, i ≤ b → b < j → (f.Joined L v x a x a b (b+1) ↔ (b-i)%2 = 1)

theorem Section.between (g : f.Section L v n x X a) (hi : Small n i) (hj : Small n j)
    (h : f.Tiled X v i j) : f.TurnsBetween L v x a i j := by
  intro b l u
  unfold Small at hi hj
  exact (g.turn (by unfold Small; omega) (by unfold Small; omega)).trans (h.2 b l u)

namespace Transition
variable (c : f.Transition L R T v n x y a)
include c

theorem rigid (hi : Small n i) (hj : Small n j) (hr : Small n r) (hs : Small n s)
    (first : f.Joined L v x a y a.target i r) (last : f.Joined L v x a y a.target j s) :
    s-j = r-i := by
  obtain ⟨X,Y,_,_,_,g,h,cut,_⟩ := c
  exact cut.rigid hi hj hr hs ((g.transfer h hi hr).mp first) ((g.transfer h hj hs).mp last)

theorem count (hi : Small n i) (hj : Small n j) (hr : Small n r) (hs : Small n s)
    (first : f.Joined L v x a y a.target i r) (last : f.Joined L v x a y a.target j s)
    (lt : i < j) (no : ∀ b e, i < b → b < j → r < e → e < s → ¬f.Joined L v x a y a.target b e) :
    ∃ m : ℕ, j-i = 2*m+1 ∧ s-r = 2*m+1 ∧
      f.TurnsBetween L v x a i j ∧ f.TurnsBetween L v y a.target r s := by
  obtain ⟨X,Y,_,_,_,g,h,cut,_⟩ := c
  have through := (g.transfer h hi hr).mp first
  have through' := (g.transfer h hj hs).mp last
  have none : ∀ b e, i < b → b < j → r < e → e < s → ¬f.Through X Y v b e := by
    intro b e l u l' u' t
    apply no b e l u l' u'
    unfold Small at hi hj hr hs
    exact (g.transfer h (by unfold Small; omega) (by unfold Small; omega)).mpr t
  obtain ⟨m,eq,eq',low,high⟩ := cut.count hi hj hr hs through through' lt none
  exact ⟨m,eq,eq',g.between hi hj low,h.between hr hs high⟩

theorem advance (free : ¬ L.optional a) (pad : -(n : ℤ) < i ∧ i < n) :
    f.Joined L v x a y a.target i i := by
  obtain ⟨X,Y,_,_,_,g,h,cut,anchor⟩ := c
  have hi : Small n i := by unfold Small; omega
  apply (g.transfer h hi hi).mpr
  rcases cut.step hi.1 hi.2 with turn|⟨r,across,bound⟩
  · rcases turn.index with t|t
    · exact (g.no_turn free hi (by unfold Small; omega) t).elim
    · exact (g.no_turn free (by unfold Small; omega) (by unfold Small; omega) t).elim
  · have z := anchor free
    have zero : Small n 0 := by unfold Small; omega
    have := (cut.project zero.1 zero.2 zero.1 zero.2 z).2
    have hr : Small n r := by unfold Small; omega
    have shift := cut.rigid zero hi zero hr z across
    rwa [show r = i by omega] at across

end Transition
end FccHP.Fold
