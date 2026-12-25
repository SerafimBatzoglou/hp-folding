module

public import FccHP.FieldTableTower

/-! The stage-specific port numbering agrees with the tower's IDs. In characteristic two a subtraction costs one table addition. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

theorem id_eq (big : Large r) (i : ℕ) (x : (fieldAt r i).F) :
    idOf (fieldAt r i) x = ((Tower.number big i).symm x).val := rfl

theorem port (big : Large r) (i : ℕ) (x : Coding.Port r i) :
    idOf (fieldAt r i) (Tower.number big i x) = x.val := by
  rw [id_eq big,Equiv.symm_apply_apply]

theorem neg (L : Level N) (x : L.F) : -x = x :=
  neg_eq_of_add_eq_zero_left (Tower.twice L.valid.two x)

theorem Ops.sub (p : Ops src L) {x y : ∀ s, (L s).F}
    (u : Element src L x) (v : Element src L y) :
    Element src L (fun s => x s - y s) := by
  simp only [sub_eq_add_neg,neg]
  exact p.add u v

theorem internal (big : Large r) (p : Value src n) (q : Value src k)
    (h : ∀ s, k s < height big (n s))
    (x : ∀ s, Coding.Port r (k s)) (w : Value src (fun s => (x s).val)) :
    Ops src (fun s => fieldAt r (k s)) ∧
    Element src (fun s => fieldAt r (k s)) (fun s => Tower.number big (k s) (x s)) :=
  ⟨stage (big := big) p q h,w.congr (fun s => (port big _ (x s)).symm)⟩

end FccHP.FieldTable
