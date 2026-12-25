import FccHP

/-! Standalone statement check. Expand the assumptions on the source and compare
actual folds with all competing folds, without mentioning optimum or certificates
in the premise of the approximation implication. -/
namespace Review
open FccHP NPComplete.CookLevin
open Threshold (Mode)

abbrev Bits := List Bool

def within (mode : Mode) (R : ℚ) (v z : ℕ) : Prop :=
  match mode with
  | .maximize => (z : ℚ) ≤ R * v
  | .minimize => (v : ℚ) ≤ R * z

def contacts {w : Word} (f : Fold w) :=
  let hydrophobic := Finset.univ.filter fun i : Fin w.length => w.get i = .H
  ∑ i ∈ hydrophobic,
    (hydrophobic.filter fun j => i.val + 1 < j.val ∧ f.pos j - f.pos i ∈ dirs).card

theorem check
    (domain : Bits → Prop) (mode : Mode) (value : Bits × Bits → Option ℕ)
    (inP : InP id domain) (size : Polynomial ℕ)
    (bounded : ∀ x, domain x → ∀ y v, value (x,y) = some v → y.length ≤ size.eval x.length)
    (evaluator : TM0ComputableInPolyTime Machine.pair Source.write value)
    (baseline : Bits → Bits) (time : TM0ComputableInPolyTime id id baseline)
    (b : ℕ) (lower : 2 ≤ b)
    (algorithm : ∀ x, domain x → ∃ v, value (x,baseline x) = some v ∧
      ∀ y z, value (x,y) = some z → within mode b v z) :
    ∃ (h inv : ℚ → ℚ) (encode : ℚ → Bits → Bits) (recover : ℚ → Bits × Bits → Bits),
      RatioPair h inv ∧
      ∀ R, 1 < R →
        Nonempty (TM0ComputableInPolyTime id id (encode R)) ∧
        Nonempty (TM0ComputableInPolyTime Machine.pair id (recover R)) ∧
        ∀ x, domain x →
          (∀ a, ∃ v, value (x,recover R (x,a)) = some v) ∧
          ∀ f : Fold (Format.word (encode R x)),
            (∀ other : Fold (Format.word (encode R x)),
              (contacts other : ℚ) ≤ h R * contacts f) →
            ∃ v, value (x,recover R (x,List.ofFn (StepCode.emit _ (StepCode.record f)))) = some v ∧
              ∀ y z, value (x,y) = some z → within mode R v z := by
  let P : Source.Problem := ⟨domain,mode,value⟩
  have apx : APX P := by
    refine ⟨⟨inP,size,bounded,evaluator,baseline,time,b,lower,?_⟩⟩
    intro x hx
    obtain ⟨v,ok,cmp⟩ := algorithm x hx
    refine ⟨v,ok,fun y z hy => ?_⟩
    change mode.near b v z
    have t := cmp y z hy
    cases mode <;> exact t
  obtain ⟨h,inv,rp,d⟩ := apx_hard P apx
  let W := fun R => if r : 1 < R then (d R r).choose else id
  let G := fun R => if r : 1 < R then (d R r).choose_spec.choose else Prod.fst
  refine ⟨h,inv,W,G,rp,?_⟩
  intro R r
  dsimp only [W,G]
  rw [dite_eq_left r,dite_eq_left r]
  obtain ⟨_,_,a,c,t⟩ := (d R r).choose_spec.choose_spec
  refine ⟨a,c,?_⟩
  intro x hx
  obtain ⟨_,_,ok,_,transfer⟩ := t x hx
  refine ⟨ok,?_⟩
  intro f good
  obtain ⟨v,e,u⟩ := transfer f (good (best_exists _).choose)
  refine ⟨v,e,fun y z hy => ?_⟩
  have q : mode.near R v z := u y z hy
  cases mode <;> exact q

#print axioms check
end Review
