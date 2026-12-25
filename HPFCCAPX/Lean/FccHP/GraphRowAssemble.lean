module

public import FccHP.GraphRowWriter

/-! The two endpoint arrays and predicate array suffice to compute the full amplification. No output dimensions, loop count or designated arrays are needed as inputs. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

def cat (x : Data × Data) := x.1 ++ x.2

theorem join {f g : Data → Data}
    (p : TM0ComputableInPolyTime id id f) (q : TM0ComputableInPolyTime id id g) :
    Nonempty (TM0ComputableInPolyTime id id (fun s => f s ++ g s)) := by
  have w := (Keep.raw home false).append (Keep.raw home true) (by decide)
  obtain ⟨a⟩ := Series.machine (F := cat) w (by decide) (by decide)
  obtain ⟨b⟩ := Keep.both p q
  exact ⟨b.comp a⟩

def produces (t : ℕ) (f : Data → Data) :=
  ∀ (n : ℕ) (B : System n), 0 < n → n ≤ B.tests → f (encode B) = center (B.step t)

def assemble (t : ℕ) (f : Data → Data) (a : Data) :=
  pre t a ++ f a ++ post t a

variable {f : Data → Data}

theorem machine (t : ℕ) (p : TM0ComputableInPolyTime id id f) :
    Nonempty (TM0ComputableInPolyTime id id (assemble t f)) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := writers t
  obtain ⟨c⟩ := join a p
  exact join c b

theorem step (h : produces t f) : update t (assemble t f) := by
  intro n B p e
  rw [assemble,h _ _ p e,GraphRow.exact B t]

theorem amplify (pos : 0 < t) (p : TM0ComputableInPolyTime id id f) (h : produces t f) :
    Nonempty (TM0ComputableInPolyTime GraphTape.input id (GraphTape.output t)) := by
  obtain ⟨w⟩ := machine t p
  exact GraphTape.machine pos w (step h)
end FccHP.GraphRow
