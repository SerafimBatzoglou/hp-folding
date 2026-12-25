module

public import FccHP.NetRun

/-! Scan the paired input prefix by halving a position. Its final separator is false even when the source is empty. -/
@[expose] public section
namespace FccHP.Net
open Source Flat Series Layout Scan NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {S X Y : Type} {C : Context S} {i j n l b k m d t r : ℕ}

variable {K R J N : S → ℕ} (idx : Cell D ≃ Fin d)

theorem pair_cell (u : Data) (i : ℕ) :
    cell (pairBits u []) i =
      if i%2 = 0 then flag (i/2 < u.length) else cell u (i/2) := by
  induction u generalizing i with
  | nil =>
    cases i <;> simp [flag,cell,pairBits]
  | cons b u ih =>
    have e : pairBits (b::u) [] = true :: b :: pairBits u [] := by simp [pairBits]
    rw [e]
    match i with
    | 0 => simp [cell,flag]
    | 1 => simp [cell]
    | i+2 =>
      have q : (i+2)/2 = i/2+1 := by omega
      have r : (i+2)%2 = i%2 := by omega
      rw [q,r,show cell (true :: b :: pairBits u []) (i+2) = cell (pairBits u []) i by
        simp [cell],ih]
      simp [flag,cell]

theorem pairQuery (a : Num C 5 N) :
    Num C 12 (fun s => cell (pairBits (C.u s) []) (N s)) := by
  have q := a.divConst (show 0 < 2 by decide)
  have h := (a.modConst (show 0 < 2 by decide)).eq (const C 0)
  have z := q.lt (lengths C).1
  refine (h.choose z (q.read false)).congr ?_
  intro s
  exact (pair_cell (C.u s) (N s)).symm
end FccHP.Net
