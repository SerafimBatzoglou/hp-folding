module

public import FccHP.CompareRead

/-! One vertex per report and one pinned vertex per bit, with powered and comparison constraints. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

variable (S : Source V A m N)

structure Channel (A : Type) where
  tag : Table.Bit → A
  read : A → Table.Bit
  law : ∀ b, read (tag b) = b

def tag (H : Channel A) (t : ℕ) (b : Table.Bit) : Report I A t := fun _ _ => H.tag b

def extract (H : Channel A) (r : Report I A t) :=
  if h : 0 < t then H.read (r ⟨0,h⟩ (fun j => Fin.elim0 j)) else 0

theorem tagged (H : Channel A) (pos : 0 < t) (b : Table.Bit) :
    extract H (tag (I := I) H t b) = b := by simp [extract,pos,tag,H.law]

abbrev Node (m N : ℕ) := Copy m N ⊕ Fin N
abbrev Main (m N t : ℕ) := Sample (Copy m N) Tags t × Fin t
abbrev Side (m N t : ℕ) := Marker m N × Trial Tags t
abbrev Tests (m N t : ℕ) := Main m N t ⊕ Side m N t

abbrev Assignment (A : Type) (m N t : ℕ) := Node m N → Report Tags A t

def pins (A : Type) (m N t : ℕ) (H : Channel A) : Table.Pins (Node m N) (Report Tags A t)
  | .inl _ => none
  | .inr _ => some (tag H t)

def reports (w : Assignment A m N t) (x : Copy m N) := w (.inl x)

def raw (H : Channel A) (w : Assignment A m N t) (j : Fin N) := extract H (w (.inr j))

variable [DecidableEq V] [DecidableEq A] (H : Channel A)

def poweredGraph (t : ℕ) := powered (motion S) (rule S) t

def checkGraph (t : ℕ) : Table.Network (Node m N) (Side m N t) (Report Tags A t) where
  left e := .inr e.1.1
  right e := .inl (answer (motion S) (reserved e.1) e.2).1
  test e p :=
    let b := p.2 e.2.1 (answer (motion S) (reserved e.1) e.2).2
    if S.read e.1.1 b = extract H p.1 then 1 else 0

def network (t : ℕ) : Table.Network (Node m N) (Tests m N t) (Report Tags A t) where
  left
    | .inl e => .inl ((poweredGraph S t).left e.1)
    | .inr e => (checkGraph S H t).left e
  right
    | .inl e => .inl ((poweredGraph S t).right e.1)
    | .inr e => (checkGraph S H t).right e
  test
    | .inl e => (poweredGraph S t).test e.1
    | .inr e => (checkGraph S H t).test e

end FccHP.Compare
