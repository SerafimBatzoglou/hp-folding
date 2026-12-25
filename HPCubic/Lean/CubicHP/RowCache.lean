module

public import CubicHP.RowRead

/-! A suffix table is a stack of unary prices with a terminal zero.
Pairing expands only the new entry. Reading past the end clips the
index to the sentinel, so the machine implements a total lookup. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Cost CubicHP.Machine.Stack NPComplete.CookLevin

def pack : List ℕ → Bits
  | [] => pairBits (unary 0) []
  | v::vs => pairBits (unary v) (pack vs)

theorem pack_drop (s : List ℕ) (j : ℕ) : (pack (s.drop j)).length ≤ (pack s).length := by
  induction s generalizing j with
  | nil => simp
  | cons v vs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,pack.eq_2,pairBits_length]
      exact (ih j).trans (Nat.le_add_left _ _)

theorem pack_step (s : List ℕ) (j : ℕ) (h : j < s.length) :
    pack (s.drop j) = pairBits (unary (entry s j)) (pack (s.drop (j+1))) := by
  rw [List.drop_eq_getElem_cons h, pack, entry, List.getElem?_eq_getElem h]
  rfl

theorem pack_at (s : List ℕ) (j : ℕ) :
    pack (s.drop (min j s.length)) =
      pairBits (unary (entry s j)) (if j < s.length then pack (s.drop (j+1)) else []) := by
  split
  next h => rw [Nat.min_eq_left h.le]; exact pack_step _ _ h
  next h =>
    rw [Nat.min_eq_right (Nat.le_of_not_lt h),List.drop_length,entry,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

variable {U : Type} {x : U → Bits} {t : U → List ℕ} {n : U → ℕ}

theorem pack_read (a : Writes x (fun u => pack (t u))) (b : Num x (fun u => (t u).length))
    (j : Num x n) : Num x (fun u => entry (t u) (n u)) := by
  let count := fun u => min (n u) (t u).length
  let state := fun u i => pack ((t u).drop i)
  have read : Writes x (fun u => state u (count u)) := by
    apply Fast.fold (a := state) (j.minimum b) a
    · intro r
      obtain ⟨p,h⟩ := a.size r
      exact ⟨p,fun u e i _ => (pack_drop _ _).trans (h u e)⟩
    · have cur := Advance.state (fun _ => ()) x count state
      have src := Advance.source (fun _ => ()) x count state
      have ix := Advance.index (fun _ => ()) x count state
      have le (v : Visit count) : v.2.val ≤ (t v.1).length :=
        (Nat.le_of_lt_succ v.2.isLt).trans (min_le_right _ _)
      have eq (v : Visit count) := pack_at (t v.1) v.2.val
      simp only [Nat.min_eq_left (le _)] at eq
      have proj := (cur.congr eq).second
      apply ((Num.lt ix (b.via Sigma.fst src)).branch proj cur).congr
      intro v
      dsimp only [state]
      split
      next => rfl
      next g =>
        have c := Nat.le_of_not_lt g
        rw [List.drop_eq_nil_of_le c,List.drop_eq_nil_of_le (Nat.le_succ_of_le c)]
  exact Fast.first (read.congr fun u => pack_at _ (n u))

theorem packed_access (a : Writes x (fun u => pack (t u))) (b : Num x (fun u => (t u).length)) :
    Access x (fun u => entry (t u)) := by
  intro V g w i src j
  exact pack_read (t := fun v => t (g v)) (a.via g src) (b.via g src) j

theorem pack_table (l h : Bool) (s : Stream) (n : ℕ) (b : s.length ≤ n) :
    (pack (table l h s)).length ≤ (222*n+1)*(s.length+1)+1 := by
  induction s with
  | nil => simp [table,pack,pairBits_length]
  | cons x xs ih =>
    have e := (bounded l h (x::xs)).trans (Nat.mul_le_mul_left _ b)
    have r : table l h (x::xs) = score l h (x::xs) :: table l h xs := rfl
    rw [r,pack,pairBits_length,unary_length,List.length_cons,Nat.mul_succ]
    have := ih (Nat.le_of_succ_le b)
    omega

end CubicHP.Ratio.Frontier.Interval.Opt
