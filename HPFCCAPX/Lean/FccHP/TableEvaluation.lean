module

public import FccHP.TableSeparation

/-! The three local predicates have a unique nearby evaluation whenever
each has failure fraction below 1/64. -/
@[expose] public section
namespace FccHP.Table
open Expander
variable {A : Type} [Fintype A] [DecidableEq A]

structure Pass (f : (A → Bit) → Bit) : Prop where
  add : defect f < 1/64
  unit : complement f < 1/64
  mul : masked f < 1/64

theorem evaluation {f : (A → Bit) → Bit} (h : Pass f) :
    ∃ i : A, (∀ x, correct f x = x i) ∧ error f i < 1/32 := by
  have s : 6*defect f < 1 := by linarith [h.add]
  obtain ⟨i,e⟩ := coordinate (map f s) (correct_one f h.add h.unit) (mul_exact f h.add h.mul)
  change ∀ x : A → Bit, correct f x = x i at e
  refine ⟨i,e,?_⟩
  have t := distance f
  simp only [e] at t
  change error f i ≤ 2 * defect f at t
  linarith [h.add]

theorem unique_near {f : (A → Bit) → Bit} (h : Pass f) :
    ∃! i : A, error f i < 1/32 := by
  obtain ⟨i,_,p⟩ := evaluation h
  exact ⟨i,p,fun j q => unique f (by linarith) (by linarith)⟩

theorem perfect (i : A) :
    let f := fun x : A → Bit => x i
    defect f = 0 ∧ complement f = 0 ∧ masked f = 0 := by
  have a (x : A → Bit) : fault (fun y => y i) x = fun _ => 0 := by
    funext y
    simp [fault,err]
  have b (x y : A → Bit) : probe (fun z => z i) x y = fun _ => 0 := by
    funext z
    simp [probe,err]
  simp [defect,a,complement,masked,b,err,avg_const]

theorem complete (i : A) : Pass (fun x : A → Bit => x i) := by
  obtain ⟨a,b,c⟩ := perfect i
  constructor <;> linarith

end FccHP.Table
