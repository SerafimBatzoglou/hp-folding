module

public import FccHP.MotionGlobal

/-! Original edge reversal acts by the same adjacency calculation. Marker copies are fixed. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree}

theorem involutive {m n : ℕ} : Function.Involutive (Normalize.swap m n) := by
  intro x
  obtain ⟨y,rfl⟩ := (idx m n).surjective x
  simp only [Normalize.swap,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rcases y with ⟨i,_|_⟩|p <;> rfl

theorem symmetric {m n : ℕ} (e : Low m n) :
    (Normalize.partner m n).symm e = Normalize.partner m n e := by
  apply (Normalize.partner m n).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (involutive e.1).symm rfl

theorem partner (p : Graph src B) (v : Value src (fun s => (z s).val))
    (r : Value src (fun s => (d s).val)) (b : Bool) :
    LowCost src B (fun s => Rotation.orient b
      (Normalize.partner (B s).tests (N s)) (z s,d s)) := by
  have a := adjCost (z := z) p v
  cases b
  · simp only [Rotation.orient,Bool.false_eq_true,↓reduceIte,symmetric]
    exact ⟨a,r⟩
  exact ⟨a,r⟩

def HighCost (src : S → Data) (B : ∀ s, System (N s)) (y : ∀ s, High (B s).tests (N s)) :=
  Value src (fun s => (y s).1.val) ∧ Code src Number.tags (fun s => (y s).2)

theorem tag (y : ∀ s, Low (B s).tests (N s)) (p : LowCost src B y)
    (a b c e : Bool) :
    HighCost src B (fun s => ((y s).1,a,b,c,e,(y s).2)) :=
  ⟨p.1,Code.map (e := Number.fin degree) (x := fun s => (y s).2) p.2
    Number.tags (fun j => (a,b,c,e,j))⟩

end FccHP.Motion
