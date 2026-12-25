module
public import TriAPX.PaintedLevel

/-! Per-level soundness from one global layout and a refined
physical label. The tables, geometry and decoded assignment are shared. -/
@[expose] public section
namespace TriAPX
variable {w : Word} {v n m t p q d : ℕ} {P : Plan w} {F : Formula v n} {X : Variables w v}

def Formula.colors (F : Formula v n) (slot : Fin m ≃ F.DiskId) (level : Fin n → Fin t)
    (pos : 0 < p) : Coloring m :=
  ⟨t,p,pos,F.diskLevel slot level⟩

theorem Plan.Layout.colored (A : P.Layout X F q d) (slot : Fin A.level.n ≃ F.DiskId)
    (users : ∀ x, A.incidence.unit x = F.users (slot x))
    (level : Fin n → Fin t) (ok : F.Independent level) (pos : 0 < p)
    (labels : A.level.Painted (F.colors slot level pos))
    (f : Fold w) (j : Fin t) :
    (failures F (P.decode X f) ∩ fiberAt level j).card*p ≤
      (41*deficit f*p + 968*(fiberAt level j).card)*d := by
  let C := F.colors slot level pos
  let B := A.level.slice C labels j
  have cover : A.incidence.Covers B (fiberAt level j) := by
    intro i m x u
    rw [users] at u
    have g := F.includeDisk slot level ok m u
    exact C.covers (inFiber.mp g)
  exact A.localized B _ cover (F.diskCount slot level j) f

end TriAPX
