module

public import FccHP.LayoutTotal

/-! The exact dimensions of every serialized source instance are polynomial functions of its raw length. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

open Polynomial

variable {P : Source.Problem} (A : Algorithm P)

noncomputable def gatePoly : Polynomial ℕ :=
  let r := A.L+C 2*A.T
  let d := C A.alphabet
  let w := (r+r+1)*d
  let k := A.length
  w+(k+1)*(d*(1+(k+1)*(1+1))) + A.T*(w*(1+d*((1+d*(1+1))+1))) +
    (A.L+A.T+1)*(1+d*(1+1))

theorem dimensions (u : Data) :
    (A.input u).t = (A.length+1).eval u.length ∧
    (A.input u).n = (gatePoly A).eval u.length ∧
    (A.input u).m = (A.L+A.T).eval u.length := by
  rw [gates_eq]
  simp only [gatePoly,Algorithm.L,Algorithm.T,eval_add,eval_mul,eval_one,eval_C,eval_X,eval_comp]
  exact ⟨rfl,rfl,rfl⟩

open Scan

def power (t : Bool) (v : ℕ) : ℕ → Term
  | 0 => .num v
  | j+1 => .op .mul (power t v j) (.len t)

theorem power_eq (u a : Data) (e : Env) (t : Bool) (v j : ℕ) :
    (power t v j).eval u a e = v * (if t then a else u).length ^ j := by
  induction j with
  | zero => simp [power,Term.eval]
  | succ j ih => rw [power,Term.eval,ih,Op.apply,Term.eval,pow_succ,mul_assoc]

theorem power_space (t : Bool) (v j : ℕ) : Machine.width (power t v j) ≤ 1 := by
  induction j <;> simp [power,Machine.width, *]

theorem accumulate (t : Bool) (p : Polynomial ℕ) (z : Term) (hz : Machine.width z ≤ 2) :
    ∃ y : Term, Machine.width y ≤ 2 ∧ ∀ u a e, y.eval u a e =
      z.eval u a e + p.eval (if t then a else u).length := by
  induction p using Polynomial.induction_on' generalizing z with
  | add p q h g =>
    obtain ⟨x,hx,ex⟩ := h z hz
    obtain ⟨y,hy,ey⟩ := g x hx
    exact ⟨y,hy,by intro u a e; rw [ey,ex,eval_add,add_assoc]⟩
  | monomial j v =>
    refine ⟨.op .add z (power t v j),?_,?_⟩
    · have := power_space t v j
      simp only [Machine.width]; omega
    intro u a e
    rw [Term.eval,Op.apply,power_eq,eval_monomial]

theorem numeric (t : Bool) (p : Polynomial ℕ) :
    ∃ y : Term, Machine.width y ≤ 2 ∧ ∀ u a e, y.eval u a e =
      p.eval (if t then a else u).length := by
  obtain ⟨y,h,v⟩ := accumulate t p (.num 0) (by decide)
  exact ⟨y,h,fun u a e => by rw [v,Term.eval,zero_add]⟩

end FccHP.Layout
