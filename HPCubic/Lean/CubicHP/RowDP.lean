module

public import CubicHP.RowCache

/-! Build the table from right to left in polynomial time. Each step
extends a known suffix and reuses the accumulator for every candidate. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Cost CubicHP.Machine.Stack

def suffix (s : Stream) (i : ℕ) := s.drop (s.length-i)

def arg (l h : Bool) (s : Stream) (t : List ℕ) := Search.winner (bid l h s t) s.length

def pay (l h : Bool) (s : Stream) (t : List ℕ) := bid l h s t (arg l h s t)

theorem suffix_step (l h : Bool) (s : Stream) (i : ℕ) :
    table l h (suffix s (i+1)) =
    let t := table l h (suffix s i)
    if i < s.length then pay l h (suffix s (i+1)) t :: t else t := by
  dsimp only [suffix]
  split
  next e =>
    have a : s.length - (i+1) < s.length := by omega
    have b : s.length - (i+1) + 1 = s.length - i := by omega
    rw [List.drop_eq_getElem_cons a,b]
    rfl
  next e =>
    rw [show s.length - (i+1) = 0 by omega, show s.length - i = 0 by omega]

theorem width_eq (l h : Bool) (s : Stream) :
    width l h s = if 0 < s.length then arg l h s (table l h (s.drop 1)) + 1 else 0 := by
  cases s with
  | nil => rfl
  | cons x xs => rw [List.length_cons,ite_eq_left (Nat.succ_pos xs.length)]; rfl

variable {U : Type} {x : U → Bits} {s : U → Stream} {t : U → List ℕ}

namespace RowInput

theorem bids (a : RowInput x s) (b : Access x (fun u => entry (t u))) (l h : Bool) :
    Access x (fun u => bid l h (s u) (t u)) := by
  intro V g y i src j
  exact (((a.via g src).take j.succ).best_time l h).1.add (b g src j)

theorem arg_time (a : RowInput x s) (b : Access x (fun u => entry (t u))) (l h : Bool) :
    Num x (fun u => arg l h (s u) (t u)) :=
  Num.winner a.len (f := fun u => bid l h (s u) (t u)) (a.bids b l h)

theorem pay_time (a : RowInput x s) (b : Access x (fun u => entry (t u))) (l h : Bool) :
    Num x (fun u => pay l h (s u) (t u)) :=
  a.bids b l h id (Writes.input x) (a.arg_time b l h)

theorem cache (a : RowInput x s) (l h : Bool) :
    Writes x (fun u => pack (table l h (s u))) := by
  let n := fun u => (s u).length
  let state := fun u i => pack (table l h (suffix (s u) i))
  have build : Writes x (fun u => state u (n u)) := by
    apply Fast.fold (a := state) a.len
    · exact (Writes.fixed x (pack [0])).congr fun u => by simp [state,suffix,table]
    · have limit := ((((Num.lit _ 222).mul a.len).succ.mul a.len.succ).succ).bound
      intro r
      obtain ⟨p,b⟩ := limit r
      refine ⟨p,fun u e i _ => ?_⟩
      have j : (suffix (s u) i).length ≤ (s u).length := by
        simp [suffix]
      exact (pack_table l h _ _ j).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ j)) _).trans (b u e))
    · have src := Advance.source (fun _ => ()) x n state
      have ix := Advance.index (fun _ => ()) x n state
      have cur := Advance.state (fun _ => ()) x n state
      have row := a.via Sigma.fst src
      have old := row.drop (row.len.sub ix)
      have longer := row.drop (row.len.sub ix.succ)
      let t := fun v : Visit n => table l h (suffix (s v.1) v.2.val)
      have sz : Num _ (fun v : Visit n => (t v).length) :=
        old.len.succ.congr fun _ => (length _ _ _).symm
      have fee := longer.pay_time (t := t) (packed_access cur sz) l h
      apply ((Num.lt ix row.len).branch (Fast.pair fee cur) cur).congr
      intro v
      dsimp only [state]
      rw [suffix_step]
      split <;> rfl
  exact build.congr fun u => by simp [n,state,suffix]

theorem table_read (a : RowInput x s) (l h : Bool) :
    Access x (fun u => entry (table l h (s u))) :=
  packed_access (t := fun u => table l h (s u)) (a.cache l h)
    (a.len.succ.congr fun _ => (length _ _ _).symm)

theorem score_time (a : RowInput x s) (l h : Bool) :
    Num x (fun u => score l h (s u)) :=
  a.table_read l h id (Writes.input _) (Num.lit _ 0)

theorem width_time (a : RowInput x s) (l h : Bool) :
    Num x (fun u => width l h (s u)) := by
  have arg := a.arg_time (t := fun u => table l h ((s u).drop 1))
    ((a.drop (Num.lit _ 1)).table_read l h) l h
  exact (((Num.lit _ 0).lt a.len).cond arg.succ (Num.lit _ 0)).congr fun _ =>
    (width_eq _ _ _).symm

end RowInput
end CubicHP.Ratio.Frontier.Interval.Opt
