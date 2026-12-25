module

public import CubicHP.GameTables

/-! Perfect assignments and the average loss of deterministic label recovery. -/
@[expose] public section
namespace CubicHP.LongCode.Game

open Amplify Mix
variable {V I B : Type} (G : Game V I B)
  (v : Numbering V) (i : Numbering I) (b : Numbering B)

def honest (x : V → B) : Data v i b := fun j =>
  Numbering.bit.idx (match (cells v i b).idx.symm j with
    | .inl (u,p) => p (x u)
    | .inr (e,p) => p (x (G.src e),x (G.dst e)))

theorem complete (x : V → B) (h : G.Valid x) (j : Fin (rows i b).n) :
    (G.tests v i b).accepts j (Constraint.read (G.tests v i b) (G.honest v i b x) j) = true := by
  obtain ⟨⟨e,s⟩,rfl⟩ := (rows i b).idx.surjective j
  have u (w) : vertex v i b (G.honest v i b x) w = atPoint (x w) := by
    funext p
    simp [vertex,lookup,honest,atPoint]
  have t : edge v i b (G.honest v i b x) e = atPoint (x (G.src e),x (G.dst e)) := by
    funext p
    simp [edge,lookup,honest,atPoint]
  rw [lookup_test,t,u,u]
  exact perfect (h e) s

def rate {l m k : ℕ} (T : Constraint.Tests l m k) (x : Clause.Assignment m) :=
  ((Constraint.violations T x).card : ℚ) / l

theorem rate_avg {l m k : ℕ} (T : Constraint.Tests l m k) (x : Clause.Assignment m) :
    rate T x = mean fun j => miss (T.accepts j (Constraint.read T x j)) := by
  have eq (a : Bool) : miss a = if a ≠ true then 1 else 0 := by cases a <;> simp [miss]
  simp only [rate,Constraint.violations,mean,Fintype.card_fin,eq,Finset.sum_boole]

variable [Fintype I] [Fintype B] [DecidableEq B] [Inhabited B]

def recover (y : Data v i b) (u : V) : B := decode b.order (vertex v i b y u)

omit [Inhabited B] in
theorem total (y : Data v i b) :
    rate (G.tests v i b) y = mean fun e =>
      loss (G.rel e) (edge v i b y e) (vertex v i b y (G.src e)) (vertex v i b y (G.dst e)) := by
  rw [rate_avg,(rows i b).avg,mean_pair]
  simp only [lookup_test,loss]

theorem sound (y : Data v i b) :
    G.error (recover v i b y) ≤ 100 * rate (G.tests v i b) y := by
  rw [total,← avg_mul]
  exact mean_mono fun e => charge b.order (G.rel e) _ _ _

end CubicHP.LongCode.Game
