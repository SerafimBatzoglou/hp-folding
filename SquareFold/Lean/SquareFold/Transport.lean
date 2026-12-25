module

public import SquareFold.Rotate
public import SquareFold.Plan

/-! A rank witness transports across a rotation. More generally a
change of rank names that preserves the times used in the witness
preserves all local data, guards, ray states and prices. -/
@[expose] public section
namespace SquareFold.Circle
variable {n k : ℕ} {X : Fin n → ℤ} {Y : Fin k → ℤ}

def renameMove (f : Fin n → Fin k) (m : Move n) : Move k :=
  ⟨m.rule,f m.x,f m.y,f m.u,f m.v⟩

def renamePlan (f : Fin n → Fin k) (p : Plan n) : Plan k :=
  ⟨f p.first,f p.last,renameMove f p.head,p.rest.map (renameMove f)⟩

theorem transport (f : Fin n → Fin k) (same : ∀ i, Y (f i) = X i)
    (i j : Fin n) (r : Mask) (ws : List (Move n)) :
    check Y (f i) (f j) r (ws.map (renameMove f)) = check X i j r ws ∧
    price Y (f i) (f j) (ws.map (renameMove f)) = price X i j ws := by
  induction ws generalizing i j r with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    have d : delta Y (f i) (f j) (renameMove f m) = delta X i j m := by
      simp only [renameMove,delta,same]
    have t : Test Y (f i) (f j) r (renameMove f m) ↔ Test X i j r m := by
      rw [Test,d,Test]
      simp only [renameMove,same]
    have e : after Y (f i) (f j) r (renameMove f m) = after X i j r m := by
      rw [after,d]
      rfl
    obtain ⟨a,b⟩ := ih m.x m.y (after X i j r m)
    rw [List.map_cons,check,check,price,price,e,d]
    have z : decide (Test Y (f i) (f j) r (renameMove f m)) = decide (Test X i j r m) :=
      decide_eq_decide.mpr t
    rw [z]
    simp only [renameMove,same] at a b ⊢
    rw [a,b]
    exact ⟨rfl,rfl⟩

theorem relabel {g : Fin n → ℕ} {h : Fin k → ℕ} (f : Fin n → Fin k)
    (eq : ∀ i j, dist h (f i) (f j) = dist g i j) (p : Plan n) :
    (renamePlan f p).accepts h = p.accepts g ∧
    (renamePlan f p).value h = p.value g := by
  obtain ⟨a,b⟩ := transport f (eq p.first) p.first p.last fresh p.moves
  have moves : (renamePlan f p).moves = p.moves.map (renameMove f) := rfl
  simp only [Plan.accepts,Plan.value,moves]
  change (_ && check (dist h (f p.first)) (f p.first) (f p.last) _ _) = _ ∧
    price (dist h (f p.first)) (f p.first) (f p.last) _ + _ = _
  rw [a,b]
  simp only [renamePlan,eq,and_self]

theorem relabel_rot (g : Fin n → ℕ) (a : Fin n) (p : Plan n) :
    (renamePlan (rot a) p).accepts g = p.accepts (g ∘ rot a) ∧
    (renamePlan (rot a) p).value g = p.value (g ∘ rot a) :=
  relabel _ (fun i j => (dist_rot g a i j).symm) p

end SquareFold.Circle
