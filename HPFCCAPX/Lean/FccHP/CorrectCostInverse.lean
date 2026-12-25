module

public import FccHP.CorrectCostField

/-! Compute division on every input by a bounded search over the selected field. The inverse of zero is zero. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {x y : ∀ s, F (t s)}

theorem one (src : S → Data) (t : S → ℕ) : Elem src (fun s => (1 : F (t s))) :=
  Value.congr (constant src 1) fun s => by
    change 1 = (1 : ZMod (prime (t s))).val
    rw [ZMod.val_one]

theorem inverse (x y : F K) : y = x⁻¹ ↔ x*y = 1 ∨ x = 0 ∧ y = 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [or_iff_left (by tauto)]
  exact ⟨fun e => e.symm ▸ mul_inv_cancel₀ h,fun e => by
    apply mul_left_cancel₀ h
    rw [e,mul_inv_cancel₀ h]⟩

theorem Elem.inv (p : Elem src x) (h : Value src t) :
    Elem src (fun s => (x s)⁻¹) := by
  let i := fun s => (Protect.order (prime (t s))).symm (x s)⁻¹
  refine Value.congr (locate (Unary.prime h) i ?_) (fun _ => Unary.residue _ _)
  constructor
  intro X r z q j b
  have u := p.pull z q
  have w := Elem.order (t := fun y => t (z y)) j b
  have e := (u.mul w (reindex h z q)).eq (one _ _)
  have d := (u.eq (zero _ _)).and (w.eq (zero _ _))
  refine (e.or d).iff ?_
  intro s
  rw [← inverse,← Equiv.eq_symm_apply]

theorem Elem.div (p : Elem src x) (q : Elem src y) (h : Value src t) :
    Elem src (fun s => x s / y s) :=
  (p.mul (q.inv h) h).congr fun _ => (div_eq_mul_inv _ _).symm

theorem choose {H : S → Prop} [DecidablePred H] (u : Holds src H)
    (p : Elem src x) (q : Elem src y) :
    Elem src (fun s => if H s then x s else y s) :=
  Value.congr (u.out.choose p.val q.val) fun _ => by dsimp only; split <;> rfl
end FccHP.CorrectCost
