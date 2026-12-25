module

public import CubicHP.CutDrawing

/-! Choose one cut per pair by its guaranteed score. Draw only
that cut and combine the 64 walks by actual contact count. -/
@[expose] public section
namespace CubicHP.Ratio
namespace Frontier.Interval.Edit
noncomputable section
open Bands

def scene (w : Word) (t u : Index) (j : ℕ) : Slide.Scene :=
  ⟨⟨clock w t u,j,fun o => (tableFor t u o).2.2⟩,atTime w t u⟩

def prize (w : Word) (t u : Index) (j : ℕ) :=
  let d := scene w t u j
  if 5 ≤ d.len then d.value else 0

def bestCut (w : Word) (t u : Index) :=
  Search.winner (prize w t u) (clock w t u).size

def chosen (w : Word) (t u : Index) := scene w t u (bestCut w t u)

def useCut (w : Word) (t u : Index) := cutoff ≤ minority w ∧ 5 ≤ (chosen w t u).len

instance (w : Word) (t u : Index) : Decidable (useCut w t u) := by
  unfold useCut; infer_instance

variable {w : Word} {t u : Index} {j : ℕ}

theorem balance (b : 0 < minority w) (l : j < (clock w t u).size) :
    (scene w t u j).toSchedule.OK :=
  ⟨l,(clock_correct w t u b).equal l⟩

theorem chosen_ok (h : useCut w t u) : (chosen w t u).OK w := by
  have a := lt_of_lt_of_le (by decide : 0 < cutoff) h.1
  have p := clock_correct w t u a
  have z : 0 < (clock w t u).size := Nat.add_pos_left p.left _
  exact ⟨balance a (Search.winner_lt _ _ z),h.2,fun _ l => clock_at a l,
    fun m v => clock_lt a m v⟩

def candidate (w : Word) (t u : Index) (f : Weave.Line) : Weave.Line :=
  fun i => if useCut w t u then f (Weave.tick w ((chosen w t u).zero w) i) else (i,0,0)

def Drawings : Prop :=
  ∀ t u, ∃ f : Word → Weave.Line,
    Cost.Plots (fun w => candidate w t u (f w)) ∧
    ∀ w, useCut w t u → (chosen w t u).Drawn w (f w)

/-- The cut with maximum clipped score dominates the scheduled value
of every cut for this fixed pair. -/
def PairSolver (t u : Index) (m : Solver) :=
  Cost.Program m ∧ ∀ w, cutoff ≤ minority w →
    prize w t u (bestCut w t u) ≤ (m w).score

theorem Drawings.pair (d : Drawings) (t u : Index) : ∃ m, PairSolver t u m := by
  obtain ⟨f,p,r⟩ := d t u
  let m : Solver := fun w => if e : useCut w t u then
    Weave.unroll (r w e).cycle (chosen_ok e).start_le else CubicHP.line w
  refine ⟨m,Cost.Plots.program (f := fun w => candidate w t u (f w)) p ?_,?_⟩
  · intro w i
    by_cases h : useCut w t u
    · simp [m,candidate,h,Weave.unroll]
    · simp [m,candidate,h,CubicHP.line]
  · intro w l
    unfold prize
    dsimp only
    split
    next b =>
      have e : useCut w t u := ⟨l,b⟩
      rw [show m w = _ from dite_eq_left e]
      exact (chosen_ok e).score (r w e)
    next => exact Nat.zero_le _

theorem combine (d : Drawings) (s : Finset (Index × Index)) :
    ∃ m : Solver, Cost.Program m ∧ ∀ p ∈ s, PairSolver p.1 p.2 m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,pick_program (by decide : 0 < 1),by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m,p,g⟩ := ih
    obtain ⟨f,q,e⟩ := d.pair a.1 a.2
    refine ⟨better m f,p.better q,fun z v => ⟨p.better q,fun w h => ?_⟩⟩
    rcases Finset.mem_insert.mp v with rfl|j
    · have := e w h
      unfold better; split <;> omega
    · have := (g z j).2 w h
      unfold better; split <;> omega

theorem Drawings.build (d : Drawings) : Construction := by
  obtain ⟨m,p,e⟩ := combine d Finset.univ
  refine ⟨m,p,fun w b t u => ⟨calendar w t u,calendar_perm _ _ _,fun j l => ?_⟩⟩
  have a := lt_of_lt_of_le (by decide : 0 < cutoff) b
  apply (balance (t := t) (u := u) (j := j) a l).paid
  intro v
  have h : prize w t u j ≤ (m w).score :=
    (Search.wins (prize w t u) l).trans ((e (t,u) (Finset.mem_univ _)).2 w b)
  simpa only [prize,ite_eq_left v] using h

end
end Frontier.Interval.Edit

theorem chosen_suffices (d : Frontier.Interval.Edit.Drawings) : Target := edits_suffice d.build

end CubicHP.Ratio
