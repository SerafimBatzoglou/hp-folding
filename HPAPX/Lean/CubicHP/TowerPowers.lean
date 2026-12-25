module

public import CubicHP.FormValue

/-! Use the same computation at a field point and over the polynomial
    ring. Only the correctness proof constructs polynomial objects. -/
@[expose] public section
namespace CubicHP.Tower
open Polynomial
variable {F : Type} [Field F]

namespace Chart
variable {n : ℕ} (T : Chart F n)

def initial (v : Fin n → Bool) : T.E :=
  T.coords.symm (fun i => if v i then 1 else 0)

theorem initial_inj : Function.Injective T.initial := by
  intro v w e
  have h := T.coords.symm.injective e
  funext i
  have a := congrFun h i
  cases ev : v i <;> cases ew : w i <;> simp [ev,ew] at a ⊢

def power (z : T.E) : ℕ → T.E
  | 0 => z
  | j+1 => (power z j)^2

theorem power_eq (z : T.E) (j : ℕ) : T.power z j = z^(2^j) := by
  induction j with
  | zero => simp [power]
  | succ j ih => rw [power,ih,Nat.pow_succ 2 j,pow_mul]

def evaluate (v : T.E) (a : F) := T.form (RingHom.id F) v a 1

noncomputable def polynomial (v : T.E) : F[X] := T.form C v X 1

theorem evaluate_eq (v : T.E) (a : F) :
    T.evaluate v a = (T.polynomial v).eval a := by
  change _ = evalRingHom a (T.form C v X 1)
  rw [T.natural,map_one,show (evalRingHom a) X = a by simp]
  have eq : (evalRingHom a).comp C = RingHom.id F := by ext; simp
  rw [eq]
  rfl

theorem at_root (v : T.E) : (eval₂RingHom T.embed T.x) (T.polynomial v) = v := by
  unfold polynomial
  rw [T.natural,map_one,show (eval₂RingHom T.embed T.x) X = T.x by simp]
  have eq : (eval₂RingHom T.embed T.x).comp C = (RingHom.id _).comp T.embed := by
    ext; simp
  rw [eq]
  simpa using T.value (RingHom.id _) v 1

noncomputable def table (k : ℕ) : Code.PowerTable F T.E (Fin n → Bool) k (n-1) where
  φ := eval₂RingHom T.embed T.x
  value := T.initial
  distinct := T.initial_inj
  poly v j := T.polynomial (T.power (T.initial v) j.val)
  small v j := by
    simpa [polynomial] using T.degree (T.power (T.initial v) j.val) X 1 1 (by simp) (by simp)
  power v j := by rw [T.at_root,T.power_eq]

end Chart

end CubicHP.Tower
