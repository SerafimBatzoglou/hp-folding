module

public import FccHP.RotationGlobal

/-! Global and equality edges in either direction are now unconditional polynomial-time lookups on the encoded systems. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

variable {V : Type} [DecidableEq V]

theorem wire_orient (name : Fin n → V) (L : ∀ n, Map n D) (forward : Bool) (p : Fin n × Fin D) :
    Normalize.wire name (fun m => orient forward (L m)) p =
      orient forward (Normalize.wire name L) p := by
  cases forward
  · obtain ⟨⟨v,e⟩,rfl⟩ := (Normalize.ports name D).surjective p
    rw [Normalize.route]
    apply (Normalize.wire name L).injective
    rw [Normalize.route]
    simp only [orient,Bool.false_eq_true,↓reduceIte,Equiv.apply_symm_apply]
  rfl

def equality (forward : Bool) := Port.run (global forward)

theorem equality_machine (forward : Bool) :
    Nonempty (TM0ComputableInPolyTime Machine.pair id (equality forward)) :=
  Port.machine (certified forward).1

theorem equality_exact (forward : Bool) (B : System N) (e : Normalize.Low B.tests N) :
    equality forward (endpoint e.1.val e.2.val,GraphTape.encode B) = endpoint
      (orient forward (Normalize.equality B.src) e).1.val
      (orient forward (Normalize.equality B.src) e).2.val := by
  rw [equality,Port.wire (certified forward).2,wire_orient]
  rfl

end FccHP.Rotation
