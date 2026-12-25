module

public import CubicHP.StackSteps

/-! Close the four-stack simulation with no residual storage or internal state. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open Turing NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_succ)
open scoped Classical
noncomputable section

def machine (p : Code) : FinTM2 where
  K := Port
  k₀ := .data
  k₁ := .data
  Γ := Gamma
  Λ := Label (labels p [])
  main := address (labels p []) [p]
  σ := Option Bool
  initialState := none
  m := code (labels p [])

def aux (p : Code) : TM2ComputableAux Bool Bool where
  tm := machine p
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem init (p : Code) (x : Tape) :
    initList (machine p) x = cfg (labels p []) [p] (plain x) := by
  simp only [initList,cfg,machine]
  congr 1
  funext k
  cases k <;> rfl

theorem final (p : Code) (x : Tape) :
    TM2.step (code (labels p [])) (cfg (labels p []) [] (plain x)) =
      some (haltList (machine p) x) := by
  have he : (address (labels p []) []).val = [] := by simp [address]
  simp only [cfg,TM2.step,code,he,TM2.stepAux,haltList,machine]
  congr 2
  funext k
  cases k <;> rfl

variable {p : Code} {x y : Tape} {n : ℕ}

theorem trace (h : Run p (plain x) (plain y) n) :
    StepsTo (machine p).step (initList (machine p) x) (haltList (machine p) y) (n+1) := by
  rw [init]
  exact stepsTo_succ _ (simulate _ h [] (Finset.Subset.refl _)) (final p y)

variable {U V : Type} {a : U → Tape} {b : V → Tape} {f : U → V}

def output (t : Tape) := plain (Bridge.stackOut t)

theorem poly {P : Polynomial ℕ}
    (h : ∀ u, ∃ t, t ≤ P.eval (a u).length ∧ Run p (plain (a u)) (output (b (f u))) t) :
    Poly a b f := by
  choose t le run using h
  refine Bridge.poly { toTM2ComputableAux := aux p
                       time := P + 1
                       outputsFun := ?_ }
  intro u
  change TM2OutputsInTime (machine p) (List.map id (a u))
    (some (List.map id (Bridge.stackOut (b (f u))))) _
  erw [List.map_id,List.map_id,Polynomial.eval_add,Polynomial.eval_one]
  exact ⟨⟨t u+1,trace (run u)⟩,Nat.add_le_add_right (le u) 1⟩

theorem uniform (h : ∀ u, ∃ t, Run p (plain (a u)) (output (b (f u))) t) :
    Computes a b f := by
  choose t run using h
  refine Bridge.uniform { toTM2ComputableAux := aux p
                          outputsFun := ?_ }
  intro u
  change TM2Outputs (machine p) (List.map id (a u))
    (some (List.map id (Bridge.stackOut (b (f u)))))
  erw [List.map_id,List.map_id]
  exact ⟨t u+1,trace (run u)⟩

end

end CubicHP.Machine.Stack
