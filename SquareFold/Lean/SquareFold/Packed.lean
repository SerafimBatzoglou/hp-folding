module

public import SquareFold.Region

/-! Compact storage for a proposed spacing tree. Numbers only select
witnesses. Even a malformed number must pass the original checker. -/
@[expose] public section
namespace SquareFold.Circle.Orbit
open Partial

namespace Packed
variable {n : ℕ}

def rank (n word : ℕ) : Fin (n+1) :=
  ⟨(word % 64) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

def mode (word : ℕ) : Mode :=
  match word % 4 with
  | 0 => .link
  | 1 => .low
  | 2 => .swap
  | _ => .slide

def step (n word : ℕ) : Step (n+1) :=
  ⟨mode word,rank n (word / 4),rank n (word / 256)⟩

def rest (n : ℕ) : ℕ → ℕ → List (Step (n+1))
  | 0,_ => []
  | k+1,w => step n w :: rest n k (w / 16384)

def path (n w : ℕ) : Path (n+1) :=
  ⟨rank n (w / 32),rank n (w / 2048),step n (w / 131072),
    rest n (w % 32) (w / 2147483648)⟩

def push (s : List (Partial.Tree (n+1))) (code : ℕ) : List (Partial.Tree (n+1)) :=
  if code = 0 then .impossible :: s
  else if code < 64 then
    match s with
    | no::yes::more => .branch (rank n (code-1)) yes no :: more
    | _ => []
  else .leaf (path n (code-64)) :: s

end Packed

def Ticket.packed (n : ℕ) (words : List ℕ) : Ticket :=
  ⟨n+1, (words.foldl Packed.push []).headD .impossible⟩

end SquareFold.Circle.Orbit
