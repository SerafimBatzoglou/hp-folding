module

public import CubicHP.TrackPlain

/-! In pricing order, every track defines an ordinary increasing clock.
Only the first n-4 interior anchors contribute to its prefix charges. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Scene
noncomputable section
open Weave Finset

def bill (c : Scene) (o b : Bool) (k : ℕ) :=
  ∑ i ∈ range (min (c.n-4) (k-1)), c.owe o b (i+1)

def board (c : Scene) (w : Word) (o b : Bool) : Board :=
  ⟨c.n-1,c.elapsed w o b,c.hydrophobic w o b,c.bill o b⟩

variable {c : Scene} {w : Word} {i j : ℕ} {o b : Bool}

theorem bill_mono (c : Scene) (o b : Bool) (l : i ≤ j) : c.bill o b i ≤ c.bill o b j :=
  sum_le_sum_of_subset (range_mono (by omega))

theorem bill_step (c : Scene) (o b : Bool) (i : ℕ) :
    c.bill o b (i+1) = c.bill o b i + if 0 < i ∧ i+3 < c.n then c.owe o b i else 0 := by
  unfold bill
  split
  · rw [show min (c.n-4) (i+1-1) = min (c.n-4) (i-1) + 1 by omega,sum_range_succ,
        show min (c.n-4) (i-1) + 1 = i by omega]
  rw [show min (c.n-4) (i+1-1) = min (c.n-4) (i-1) by omega,Nat.add_zero]

theorem board_charge (c : Scene) (w : Word) (o b : Bool) :
    (c.board w o b).charge = c.required o b := by
  change c.bill o b (c.n-1) = _
  rw [bill,show min (c.n-4) (c.n-1-1) = c.n-4 by omega]
  rfl

theorem along_in (c : Scene) (o b : Bool) (u : i < c.n) :
    c.base b ≤ c.along o b i ∧ c.along o b i < c.base b + c.n := by
  unfold along read
  split <;> omega

theorem along_lt (c : Scene) (o b : Bool) (u : i < c.n) : c.along o b i < 2*c.n := by
  have := (c.along_in o b u).2
  have : c.base b ≤ c.n := by cases b <;> simp [base]
  omega

namespace OK
variable (g : c.OK w)
include g

theorem elapsed_first (o b : Bool) : c.elapsed w o b 0 = 0 := by
  have := g.pos
  have f : c.base b + (c.n-1) = c.base b + c.n - 1 := by omega
  cases e : c.rev o <;> simp [elapsed,e,along,read,duration,startAt,endAt,f]

theorem elapsed_last (o b : Bool) : c.elapsed w o b (c.n-1) = c.duration w o b := by
  have := g.pos
  have f : c.base b + (c.n-1) = c.base b + c.n - 1 := by omega
  cases e : c.rev o <;> simp [elapsed,e,along,read,duration,startAt,endAt,f]

theorem elapsed_lt (o b : Bool) (l : i < j) (u : j < c.n) :
    c.elapsed w o b i < c.elapsed w o b j := by
  obtain ⟨a,z⟩ := c.along_in o b (l.trans u)
  obtain ⟨r,v⟩ := c.along_in o b u
  have := g.window o b a z
  have := g.window o b r v
  unfold elapsed read duration
  by_cases e : c.rev o = true
  · have m : c.along o b j < c.along o b i := by simp [along,read,e]; omega
    have := g.mark_lt o m (c.along_lt o b (l.trans u))
    rw [ite_eq_left e,ite_eq_left e]; omega
  have m : c.along o b i < c.along o b j := by simp [along,read,e,l]
  have := g.mark_lt o m (c.along_lt o b u)
  rw [ite_eq_right e,ite_eq_right e]; omega

theorem elapsed_even (o b : Bool) (u : i < c.n) : c.elapsed w o b i % 2 = 0 := by
  have := g.even o (c.along_lt o b u)
  have a : c.startAt w o b % 2 = o.toNat :=
    g.even o (by cases b <;> simp [base] <;> omega)
  have z : c.endAt w o b % 2 = o.toNat :=
    g.even o (by cases b <;> simp [base] <;> omega)
  unfold elapsed read duration
  split <;> omega

theorem board_ok (o b : Bool) : (c.board w o b).OK := by
  have := g.pos
  refine ⟨g.elapsed_first o b,?_,?_,?_,fun l _ => bill_mono _ _ _ l⟩
  · simp [board,bill]
  · intro i j l u
    change j ≤ c.n-1 at u
    exact g.elapsed_lt _ _ l (by omega)
  intro i u
  change i ≤ c.n-1 at u
  exact g.elapsed_even _ _ (by omega)

theorem canonical {f : Line} (r : (c.board w o b).Draw true f) : c.Canonical w o b f := by
  have e : (c.board w o b).duration = c.duration w o b := g.elapsed_last o b
  have := g.pos
  have l : (c.board w o b).width + 1 = c.n := by simp [board]; omega
  constructor
  · rw [← e]; exact r.run
  · intro i v
    rw [← l]
    exact r.clear (by omega)
  · intro i u
    exact r.pins i (by omega)
  rw [← e,← board_charge c w o b]
  exact r.score

end OK
end
end CubicHP.Ratio.Slide.Scene
