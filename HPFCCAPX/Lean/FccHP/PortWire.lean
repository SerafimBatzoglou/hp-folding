module

public import FccHP.PortMachine

/-! An exact reduction of any equality permutation on the copies to one rotation on a fiber. -/
@[expose] public section
namespace FccHP.Port
open GraphTape (encode)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N v m n t i j r : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

open Occurrence

theorem done (a : Data) (x i d : ℕ) :
    finish (Orbit.clock x (endpoint i d),a) = endpoint (Occurrence.select a x i) d := by
  simp only [finish,clock]
  rw [head,value,tail _ 1,tail _ 0,tail _ 2,tail _ 1,(decode i d).1,(decode i d).2]

variable {D : ℕ} {L : ∀ n, Equiv.Perm (Fin n × Fin D)} {f : Data → Data}

theorem wire (h : Routes L f) (B : System N) (z : Normalize.Copy B.tests N) (d : Fin D) :
    run f (endpoint z.val d.val,encode B) =
      endpoint (Normalize.wire (Normalize.owner B.src) L (z,d)).1.val
        (Normalize.wire (Normalize.owner B.src) L (z,d)).2.val := by
  let name := Normalize.owner B.src
  let v := name z
  let i := localIndex B z
  have p := ranked B z
  have e : Normalize.ports name D ⟨v,i,d⟩ = (z,d) :=
    Prod.ext p.2.2 rfl
  have a := Normalize.route name L v (i,d)
  rw [e] at a
  simp only [run,prepare,request,(decode z.val d.val).1,(decode z.val d.val).2]
  rw [Occurrence.exact B z,p.1,p.2.1,echo_ok,h,done,select_eq,a]
  rfl

theorem equality {f : Data → Data} (h : Routes Mix.global f)
    (B : System N) (e : Normalize.Low B.tests N) :
    run f (endpoint e.1.val e.2.val,encode B) = endpoint
      (Normalize.equality B.src e).1.val (Normalize.equality B.src e).2.val :=
  wire h B e.1 e.2

end FccHP.Port
