module

public import FccHP.TableRelation

/-! Four addresses and a Boolean decision rule, with repetitions for shorter checks. -/
@[expose] public section
namespace FccHP.Table
open Expander
structure Query (V : Type) where
  atBit : Fin 4 → V
  check : (Fin 4 → Bit) → Bool

variable {V A B : Type}

def miss (q : Query V) (read : V → Bit) : ℚ :=
  if q.check (read ∘ q.atBit) then 0 else 1

def ask (a b c d : V) (p r : Bit → Bit → Bit → Bit → Bit) : Query V where
  atBit
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  check h := decide (p (h 0) (h 1) (h 2) (h 3) = r (h 0) (h 1) (h 2) (h 3))

theorem ask_miss (a b c d : V) (p r : Bit → Bit → Bit → Bit → Bit) (read : V → Bit) :
    miss (ask a b c d p r) read =
    err (p (read a) (read b) (read c) (read d)) (r (read a) (read b) (read c) (read d)) := by
  simp [miss,ask,err]

abbrev Masks (A : Type) := (A → Bit) × (A → Bit) × (A → Bit)

def internal (loc : (A → Bit) → V) (m : Masks A) : Fin 3 → Query V
  | 0 => ask (loc (m.1 + m.2.1)) (loc m.1) (loc m.2.1) (loc m.1)
    (fun a _ _ _ => a) (fun _ x y _ => x+y)
  | 1 => ask (loc (m.1 + 1)) (loc m.1) (loc m.1) (loc m.1)
    (fun a _ _ _ => a) (fun _ x _ _ => x+1)
  | 2 => ask (loc (m.2.2+m.1*m.2.1)) (loc m.2.2) (loc m.1) (loc m.2.1)
    (fun a _ _ _ => a) (fun _ z x y => z+x*y)

def cross (loc : (A → Bit) → V) (aux : (B → Bit) → V)
    (π : B → A) (s : A → Bit) (z : B → Bit) :=
  ask (aux (z+s ∘ π)) (aux z) (loc s) (aux z)
    (fun a _ _ _ => a) (fun _ b c _ => b+c)

def member (loc : (A → Bit) → V) (R z : A → Bit) :=
  ask (loc (z+R)) (loc z) (loc z) (loc z) (fun a _ _ _ => a) (fun _ b _ _ => b+1)

end FccHP.Table
