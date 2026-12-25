module

public import FccHP.CorrectCostNearest

/-! Uniform arithmetic for the exact prime selected at the witness length. A field entry is its least nonnegative residue. -/
@[expose] public section
namespace FccHP.CorrectCost
open Program NPComplete.CookLevin
open Format (Input Data unaries)
open Scan (cell flag)
open Column (reindex Read)
open Scan (Counts site)
open Protect ProbeCost
open Physical (Rows Holds holds every le)
variable {S X : Type} {src a b : S → Data} {i j k t n m p g : S → ℕ} {N M K : ℕ} {R : ℚ}
variable {D E : Type} {bits : ℕ} {pos : 0 < bits} {d o : S → ℕ}
variable {P : Source.Problem} {A : Source.Algorithm P}

abbrev F (t : ℕ) := ZMod (prime t)

def Elem (src : S → Data) (x : ∀ s, F (t s)) := Value src (fun s => (x s).val)
variable {x y : ∀ s, F (t s)}

theorem Elem.val (p : Elem src x) : Value src (fun s => (x s).val) := p

theorem Elem.pull (p : Elem src x) {r : X → Data} (g : X → S) (u : Output r (fun w => src (g w))) :
    Elem r (fun w => x (g w)) := reindex p.val g u

theorem Elem.congr (p : Elem src x) (e : ∀ s, x s = y s) : Elem src y := (funext e) ▸ p

theorem Elem.order (i : ∀ s, Fin (prime (t s))) (q : Value src (fun s => (i s).val)) :
    Elem src (fun s => Protect.order (prime (t s)) (i s)) :=
  Value.congr q fun _ => (Unary.value _ _).symm

theorem zero (src : S → Data) (t : S → ℕ) : Elem src (fun s => (0 : F (t s))) :=
  Value.congr (constant src 0) fun _ => ZMod.val_zero.symm

theorem Elem.add (p : Elem src x) (q : Elem src y) (h : Value src t) :
    Elem src (fun s => x s + y s) :=
  Value.congr ((p.val.add q.val).mod (Unary.prime h)) fun _ => (ZMod.val_add _ _).symm

theorem Elem.mul (p : Elem src x) (q : Elem src y) (h : Value src t) :
    Elem src (fun s => x s * y s) :=
  Value.congr ((p.val.mul q.val).mod (Unary.prime h)) fun _ => (ZMod.val_mul _ _).symm

theorem Elem.sub (p : Elem src x) (q : Elem src y) (h : Value src t) :
    Elem src (fun s => x s - y s) := Unary.sub h x y p q

theorem Elem.pow (p : Elem src x) (h : Value src t) (q : Value src i) :
    Elem src (fun s => x s ^ (i s)) :=
  Value.congr (Unary.modPow p.val q (Unary.prime h) (fun _ => NeZero.pos _))
    fun _ => (Unary.modPower _ _ _).symm

theorem Elem.eq (p : Elem src x) (q : Elem src y) : Holds src (fun s => x s = y s) :=
  (holds (p.val.eq q.val)).iff fun s => by
    constructor
    · intro e
      have k := congrArg (fun n : ℕ => (n : F (t s))) e
      simpa using k
    exact fun e => congrArg ZMod.val e
end FccHP.CorrectCost
