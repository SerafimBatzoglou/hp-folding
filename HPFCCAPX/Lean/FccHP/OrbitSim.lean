module

public import FccHP.OrbitDevice

/-! Lift arbitrary finite runs into the controller. On halting, the scan state reads the next continuation bit. -/
@[expose] public section
namespace FccHP.Orbit
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

def lift (D : Device) (x : Config D) : Cfg Symbol (Phase D.Λ) :=
  ⟨Phase.run x.q,x.Tape⟩

theorem one {x y : Config D} (e : step D.M x = some y) :
    step (loop D) (lift D x) = some (lift D y) := by
  obtain ⟨q,T⟩ := x
  simp only [step] at e
  cases h : D.M q T.head with
  | none => simp [h] at e
  | some z =>
    obtain ⟨q',s⟩ := z
    simp only [h,Option.map_some,Option.some.injEq] at e
    subst y
    cases s <;> simp [step,loop,lift,h]

theorem lifted {x y : Config D} (e : StepsTo (step D.M) x y t) :
    Run D (lift D x) (lift D y) t := by
  induction t generalizing x with
  | zero =>
    have a : some x = some y := e
    cases a
    exact stepsTo_zero _ _
  | succ t ih =>
    obtain ⟨z,f,g⟩ := stepsTo_cons_inv _ e
    exact stepsTo_cons _ (one (D := D) f) (ih g)

def atTest (D : Device) (u : Data) : Cfg Symbol (Phase D.Λ) :=
  ⟨Phase.test,dropTape [] u⟩

theorem enter (D : Device) (u : Data) :
    Run D (atTest D (true::u)) (lift D (init (tapeSymbols u))) 2 := by
  have a : step (loop D) (atTest D (true::u)) =
      some ⟨.start,dropBlank u⟩ := by
    simp [step,loop,atTest,dropTape,dropBlank,Tape.write_mk']
  have e : step (loop D) ⟨.start,dropBlank u⟩ =
      some (lift D (init (tapeSymbols u))) := by
    simp [step,loop,lift,init,dropBlank_move_right,dropTape_start]
  exact stepsTo_cons _ a (stepsTo_cons _ e (stepsTo_zero _ _))

theorem leave (D : Device) (u : Data) :
    Run D (atTest D (false::u)) ⟨.stop,Tape.mk₁ (tapeSymbols u)⟩ 2 := by
  have a : step (loop D) (atTest D (false::u)) = some ⟨.finish,dropBlank u⟩ := by
    simp [step,loop,atTest,dropTape,dropBlank,Tape.write_mk']
  have e : step (loop D) ⟨.finish,dropBlank u⟩ =
      some ⟨.stop,Tape.mk₁ (tapeSymbols u)⟩ := by
    simp [step,loop,dropBlank_move_right,dropTape_start]
  exact stepsTo_cons _ a (stepsTo_cons _ e (stepsTo_zero _ _))
end FccHP.Orbit
