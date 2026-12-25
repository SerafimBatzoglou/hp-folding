module

public import FccHP.RecoverCostFrame

/-! Specialize the binary verification predicate to the exact target. Even a feasible zero-score fold is accepted. -/
@[expose] public section
namespace FccHP.RecoverCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex)
variable {S X : Type} {src a b : S → Data} {i j k n : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {P : Source.Problem} {A : Source.Algorithm P}

variable {b₀ : ℕ} (h : 2 ≤ b₀) (v : 1 < R) (z : Format.Source) (w : Data)

def legal (u : Word) (a : Data) : Prop :=
  (Format.check (Format.letters u) a).isSome = true

instance (u : Word) (a : Data) : Decidable (legal u a) := by
  unfold legal
  infer_instance

theorem legal_iff (u : Word) (a : Data) : legal u a ↔
    ∃ f : Protect.Bits (StepCode.size u), a = List.ofFn f ∧
      StepCode.Valid (StepCode.parse u f) := by
  unfold legal Format.check
  rw [Format.word_letters]
  cases e : Format.get (StepCode.size u) a with
  | none =>
    simp only [Option.bind_eq_bind,Option.bind_none,Option.isSome_none,Bool.false_eq_true,
      false_iff,not_exists,not_and]
    intro f eq
    rw [← Format.get_iff,e] at eq
    contradiction
  | some f =>
    have eq := (Format.get_iff _ _).mp e
    simp only [Option.bind_eq_bind,Option.bind_some,StepCode.verify]
    split
    · rename_i p
      exact iff_of_true rfl ⟨_,eq,p⟩
    rename_i p
    refine iff_of_false (by decide) ?_
    rintro ⟨g,d,k⟩
    have t := Option.some.inj (e.symm.trans ((Format.get_iff _ _).mpr d))
    exact p (t.symm ▸ k)

theorem rejected (e : ¬ legal (z.target h v) w) :
    z.recover h v w = List.ofFn z.val.baseline := by
  unfold Format.Source.recover
  split
  · rfl
  rename_i f d
  have no : ¬ StepCode.Valid (StepCode.parse (z.target h v) f) :=
    fun p => e ((legal_iff _ _).mpr ⟨_,(Format.get_iff _ _).mp d,p⟩)
  exact congrArg List.ofFn (ite_eq_right no)

theorem accepted (f : Protect.Bits (StepCode.size (z.target h v)))
    (d : StepCode.Valid (StepCode.parse (z.target h v) f)) :
    z.recover h v (List.ofFn f) = List.ofFn
      ((z.val.obj.compile z.val.mode z.val.baseline z.property.2 h v).2
        (StepCode.points (StepCode.parse (z.target h v) f))) := by
  rw [Format.Source.recover,Format.get_ofFn]
  exact congrArg List.ofFn (ite_eq_left d)
end FccHP.RecoverCost
