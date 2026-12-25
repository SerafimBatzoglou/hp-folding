module

public import FccHP.KeepGap

/-! Follow a bounded computation one step at a time with the saved input out of reach. -/
@[expose] public section
namespace FccHP.Keep
open Turing TM0 NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo stepsTo_zero stepsTo_cons stepsTo_trans stepsTo_cons_inv)
open Source (Device Symbol Config)
open Format (Data)
variable {D : Device} {i j n k m t : ℕ} {u v a : Data}

def wrapped (D : Device) (q : D.Λ) (y : Tape Symbol) : Cfg Symbol (Phase D.Λ) :=
  ⟨.run q,y⟩

theorem one {x z : Config D} {y : Tape Symbol}
    (e : step D.M x = some z) (h : Gap u n x.Tape y) (p : 0 < n) :
    ∃ y' m, step (driver D) (wrapped D x.q y) = some (wrapped D z.q y') ∧
      Gap u m z.Tape y' ∧ n ≤ m+1 ∧ m ≤ n+1 := by
  obtain ⟨q,t⟩ := x
  change Gap u n t y at h
  simp only [step] at e
  cases g : D.M q t.head with
  | none => simp [g] at e
  | some s =>
    obtain ⟨q',r⟩ := s
    simp only [g,Option.map_some,Option.some.injEq] at e
    subst z
    cases r with
    | write b =>
      refine ⟨y.write b,n,?_,h.write b,by omega,by omega⟩
      simp [step,driver,wrapped,← h.1,g]
    | move d =>
      cases d with
      | left =>
        refine ⟨y.move .left,n-1,?_,h.left p,by omega,by omega⟩
        simp [step,driver,wrapped,← h.1,g]
      | right =>
        refine ⟨y.move .right,n+1,?_,h.right,by omega,by omega⟩
        simp [step,driver,wrapped,← h.1,g]

theorem follow {x z : Config D} {y : Tape Symbol}
    (e : StepsTo (step D.M) x z t) (h : Gap u n x.Tape y) (p : t < n) :
    ∃ y' m, Run D (wrapped D x.q y) (wrapped D z.q y') t ∧
      Gap u m z.Tape y' ∧ 0 < m ∧ m ≤ n+t := by
  induction t generalizing x y n with
  | zero =>
    have a : some x = some z := e
    cases a
    exact ⟨y,n,stepsTo_zero _ _,h,p,by omega⟩
  | succ t ih =>
    obtain ⟨x',f,g⟩ := stepsTo_cons_inv _ e
    obtain ⟨v,r,w,b,i,j⟩ := one (D := D) f h (by omega)
    obtain ⟨y',m,l,c,s,k⟩ := ih g b (by omega)
    exact ⟨y',m,stepsTo_cons _ w l,c,s,by omega⟩
end FccHP.Keep
