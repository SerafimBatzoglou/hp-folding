module

public import CubicHP.WalkIndependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Uniform averaging over all splits makes both length votes independent. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
abbrev Split (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev steps (d : ℕ) := 2*d+1
def index {d : ℕ} (s : Split d) : Fin (steps d) :=
  ⟨s.1.val+s.2.val,by unfold steps; omega⟩
def position {d : ℕ} (s : Split d) : Fin (steps d) :=
  ⟨s.1.val,by unfold steps; omega⟩

def slot (d : ℕ) : Split d ↪ Fin (steps d) × Fin (steps d) where
  toFun s := (index s,position s)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    simp only [Prod.mk.injEq,index,position,Fin.mk.injEq] at h
    congr 1 <;> exact Fin.ext (by omega)

namespace Graph
variable {V A B : Type} [DecidableEq B] [Inhabited A] [Fintype V] [Fintype A]
  (G : Graph V A) (p : V → List A → B) (x : V → B) (m : V × A → ℚ)

def splitCost (d : ℕ) (s : Split d) :=
  mean fun v => mean fun l : Tape A (steps d) => G.credit p x m v (List.ofFn l) s.1.val s.2.val

theorem all_splits (d : ℕ) :
    mean (G.splitCost p x m d) = mean fun e : V × A =>
      m e * (G.support p d e.1 (x e.1) * G.support p d (G.turn e).1 (x (G.turn e).1)) := by
  have eq (s : Split d) : G.splitCost p x m d s = mean fun e : V × A =>
      m e * (G.vote p e.1 (x e.1) s.1.val * G.vote p (G.turn e).1 (x (G.turn e).1) s.2.val) :=
    G.independent p x m (index s).isLt
  rw [funext eq,avg_flip]
  congr 1
  funext e
  rw [mean_pair]
  simp only [support,avg_mul,avg_right]

variable [Fintype B]

theorem lower (o : Order B) (d : ℕ) (size : Fintype.card B = 8)
    (nn : ∀ e, 0 ≤ m e) :
    mean (density m)/64 ≤ mean (G.splitCost p (G.label p o d) m d) := by
  have same_mean : mean (density m) = mean m := (mean_pair m).symm
  rw [G.all_splits,same_mean,div_eq_mul_inv,← avg_right]
  refine mean_mono fun e => mul_le_mul_of_nonneg_left ?_ (nn e)
  have l := G.best p o d e.1 size
  have r := G.best p o d (G.turn e).1 size
  exact (show (64:ℚ)⁻¹ ≤ (1/8)*(1/8) from by norm_num).trans
    (mul_le_mul l r (by norm_num) (by linarith))

end Graph

end CubicHP.PortWalk
