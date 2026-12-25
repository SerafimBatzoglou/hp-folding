module

public import CubicHP.StackBridge

/-! Four binary stacks and timed control flow with a branch on the popped symbol. -/
@[expose] public section
namespace CubicHP.Machine.Stack

inductive Port
  | data | work | frame | aux
  deriving DecidableEq

instance : Fintype Port where
  elems := {.data,.work,.frame,.aux}
  complete := by intro k; cases k <;> simp

abbrev Store := Port → Tape

def set (s : Store) (k : Port) (x : Tape) : Store := Function.update s k x
def push (s : Store) (k : Port) (b : Bool) := set s k (b :: s k)
def pop (s : Store) (k : Port) := set s k (s k).tail

inductive Code
  | skip
  | put (k : Port) (b : Bool)
  | seq (p q : Code)
  | read (k : Port) (again : Option Bool → Bool) (body : Option Bool → Code)

infixr:62 " ;;ₛ " => Code.seq

/-- Each control transfer costs one step. A read always consumes the top symbol
    if present. Its branch decides independently whether to repeat. -/
inductive Run : Code → Store → Store → ℕ → Prop
  | skip (s) : Run .skip s s 1
  | put (k b s) : Run (.put k b) s (push s k b) 1
  | seq {p q s u v i j} : Run p s u i → Run q u v j → Run (p ;;ₛ q) s v (i+j+1)
  | exit {k again body s v i} (a : Option Bool) : (s k).head? = a → again a = false →
      Run (body a) (pop s k) v i → Run (.read k again body) s v (i+1)
  | repeat {k again body s u v i j} (a : Option Bool) : (s k).head? = a → again a = true →
      Run (body a) (pop s k) u i → Run (.read k again body) u v j →
      Run (.read k again body) s v (i+j+1)

def pack (d w f a : Tape) : Store
  | .data => d
  | .work => w
  | .frame => f
  | .aux => a

def plain (x : Tape) := pack x [] [] []

end CubicHP.Machine.Stack
