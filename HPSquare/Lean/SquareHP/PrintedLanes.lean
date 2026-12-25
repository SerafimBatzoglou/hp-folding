module

public import SquareHP.LaneShapes

/-! Realize a single ordinary, numbered or activated spacer directly
    at its indices in the generator. No case split on a matching. -/
@[expose] public section
namespace SquareHP

theorem Draw.Parallel.adjust {d : ℕ} {u v S} (p : Parallel d u S)
    (e : ∀ i, i ≤ 4 → v i = u i) : Parallel d v S := by
  refine ⟨?_,p.exclusive⟩
  intro i h
  rw [e i h]
  exact p.run i h

namespace Rails.Size.Plan
open Draw
variable (P : Plan) {l j a u : ℕ}

def laneSteps (l k r : ℕ) := P.program.intra (l+r) k

def shiftAt (l j a : ℕ) : ℤ :=
  if a = 31+33*j then 118-((P.z l j:ℤ)+1) else 0

theorem activation_lanes (H : P.Scaled) (h : Program.Block l) (b : j < P.size.countF l)
    (p : AtActivation j a) :
    Parallel 118 (P.laneSteps l (P.place l a))
      (activeShape P.rise (P.z l j) (P.shiftAt l j a)) := by
  have z : 118 < P.z l j := by have := H.active_bounds h b; omega
  have even : P.z l j%2 = 0 := by unfold Plan.z Z; split_ifs <;> omega
  have A : P.shiftAt l j a ≤ 0 := by unfold shiftAt; split <;> omega
  have B : 118 ≤ P.shiftAt l j a + P.z l j + 1 := by unfold shiftAt; split <;> omega
  apply (active_pair (show 0 < P.rise by unfold rise; omega) z even A B).parallel.adjust
  intro i hi
  exact P.active_step h b p ⟨i,by omega⟩

theorem numbered_lanes (h : Program.Block l) (b : j ≤ P.size.countF l) (m : u ≤ 3) :
    Parallel (P.size.V j u).toNat (P.laneSteps l (P.place l (number j u)))
      (markShape (P.size.V j u).toNat) := by
  apply (mark_pair (P.size.legal_V b u)).parallel.adjust
  intro i hi
  rw [laneSteps,P.read h hi]
  exact P.list_code l i b m

theorem plain_lanes (h : Program.Block l) (b : P.size.kind l a = .plain) :
    Parallel 118 (P.laneSteps l a) (fun i => rect 0 i (118+1) 1) := by
  apply (straight_parallel 118).adjust
  intro i hi
  rw [laneSteps,P.read h hi,listStep,b,dist]

def wallLanes (i : ℕ) := if i = 3 then rect 0 3 (P.S+1) 1 else wallShape P.S i

theorem wall_run (i : ℕ) (h : i ≤ 3) :
    Run (0,i) (P.S,i) (P.program.intra i P.size.baseLink+1) (P.wallLanes i) := by
  change Run _ _ (P.intra i P.size.baseLink+1) _
  rw [intra,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left rfl,wallLanes]
  split
  next e =>
    subst i
    exact (straight_parallel P.S).run 3 (by decide)
  next e =>
    have u := (wall_pair P.legal_S).parallel
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact u.run 0 (by decide)
    · exact u.run 1 (by decide)
    exact u.run 2 (by decide)

theorem wall_low {i : ℕ} (h : i ≤ 2) {p : Site} (a : wallShape P.S i p) : p.2 ≤ 2 := by
  unfold wallShape bank at a
  split_ifs at a
  · have := (wall_pair P.legal_S).olimit _ a
    unfold down at this
    dsimp at this
    omega
  · have := (wall_pair P.legal_S).ilimit _ a
    unfold down at this
    dsimp at this
    omega
  all_goals first | omega | (unfold rect at a; omega)

theorem wall_exclusive {i j : ℕ} (a : i ≤ 3) (b : j ≤ 3) {p : Site}
    (u : P.wallLanes i p) (v : P.wallLanes j p) : i = j := by
  unfold wallLanes at u v
  split_ifs at u v
  · omega
  · have := P.wall_low (i := j) (by omega) v
    unfold rect at u
    omega
  · have := P.wall_low (i := i) (by omega) u
    unfold rect at v
    omega
  exact (wall_pair P.legal_S).parallel.exclusive i (by omega) j (by omega) p u v

end Rails.Size.Plan
end SquareHP
