module

public import CubicHP.RowTrace
public import CubicHP.FiniteTable

/-! Machine cost of a local bid. The input interface provides random
access to letters on the physical alphabet, with zero outside the row. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Cost CubicHP.Machine.Stack

theorem reset_index (s : Stream) : reset s ↔
    0 < s.length ∧ short (entry s (s.length-1)) ∧
    ∀ i < s.length-1, ¬short (entry s i) := by
  induction s with
  | nil => simp [reset]
  | cons x s ih =>
    cases s with
    | nil => simp [reset,entry]
    | cons y ys =>
      have step : (∀ i < ys.length+1, ¬short (entry (x::y::ys) i)) ↔
          ¬short x ∧ ∀ i < ys.length, ¬short (entry (y::ys) i) := by
        constructor
        · intro h
          exact ⟨h 0 (Nat.succ_pos _),fun i b => h (i+1) (Nat.succ_lt_succ b)⟩
        · rintro ⟨a,h⟩ (_|i) b
          · exact a
          · exact h i (Nat.lt_of_succ_lt_succ b)
      rw [reset]
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.succ_pos,true_and,step] at ih ⊢
      change _ ↔ short (entry (y::ys) ys.length) ∧ _
      split
      · next g => simp [g]
      · next g => simp [ih,g]

structure RowInput {U : Type} (x : U → Bits) (s : U → Stream) : Prop where
  len : Num x (fun u => (s u).length)
  read : Access x (fun u => entry (s u))
  small : ∀ u i, entry (s u) i ≤ 18

variable {U V : Type} {x : U → Bits} {w : V → Bits} {s : U → Stream}
  {n : U → ℕ}

namespace RowInput

theorem via (a : RowInput x s) (g : V → U) (src : Writes w (fun v => x (g v))) :
    RowInput w (fun v => s (g v)) :=
  ⟨a.len.via g src,Access.via (s := fun u => entry (s u)) a.read g src,fun v => a.small (g v)⟩

theorem drop (a : RowInput x s) (i : Num x n) : RowInput x (fun u => (s u).drop (n u)) where
  len := (a.len.sub i).congr fun _ => List.length_drop.symm
  read := by
    intro W g y j src b
    exact (a.read g src ((i.via g src).add b)).congr fun _ => by
      simp only [entry,List.getElem?_drop]
  small := by
    intro u j
    simpa only [entry,List.getElem?_drop] using a.small u (n u+j)

theorem take (a : RowInput x s) (i : Num x n) : RowInput x (fun u => (s u).take (n u)) where
  len := (i.minimum a.len).congr fun _ => List.length_take.symm
  read := by
    intro W g y j src b
    apply ((b.lt (i.via g src)).cond (a.read g src b) (Num.lit _ 0)).congr
    intro v
    simp only [entry,List.getElem?_take]
    split <;> rfl
  small := by
    intro u j
    simp only [entry,List.getElem?_take]
    split
    · exact a.small _ _
    · exact Nat.zero_le _

theorem letter (a : RowInput x s) (i : Num x n) (t : ℕ → Bool) :
    Test x (fun u => t (entry (s u) (n u))) := by
  have b : Num x (fun u => entry (s u) (n u)) := a.read id (Writes.input x) i
  exact ⟨_,(b.capped 18).lookup fun z => [t z.val],fun u => by
    simp [LocalPlan.cap, Nat.min_eq_right (a.small u (n u))]⟩

theorem wait (a : RowInput x s) : Test x (fun u => reset (s u)) := by
  have m := a.len.sub (Num.lit _ 1)
  have b := Num.all m (p := fun u i => ¬short (entry (s u) i)) (by
    intro W g y i src j
    exact ((a.via g src).letter j short).neg)
  exact (((Num.lit _ 0).lt a.len).and ((a.letter m short).and b)).iff fun u =>
    (reset_index _).symm

theorem check (a : RowInput x s) (b : Bool) (ts : List (ℕ → Bool)) :
    Test x (fun u => scan b ts (s u)) := by
  induction ts generalizing s with
  | nil =>
    cases b with
    | false => exact (a.len.eq (Num.lit _ 0)).iff fun u => by simp [scan]
    | true => exact a.wait
  | cons t ts ih =>
    have pos := (Num.lit _ 0).lt a.len
    have e := a.letter (Num.lit _ 0) t
    apply (pos.and (e.and (ih (a.drop (Num.lit _ 1))))).iff
    intro u
    cases s u <;> simp [scan,entry]

theorem pick (a : RowInput x s) (ps : List Pattern) :
    Num x (fun u => (select (s u) ps).fee) ∧ Num x (fun u => (select (s u) ps).tag) := by
  induction ps with
  | nil => exact ⟨Num.lit _ 0,Num.lit _ 0⟩
  | cons p ps ih =>
    have t := (a.check p.wait p.tests).and (ih.1.lt (Num.lit _ p.fee))
    constructor
    · apply (t.cond (Num.lit _ p.fee) ih.1).congr
      intro u; simp only [select,valid]; split <;> rename_i h <;> simp [h]
    · apply (t.cond (Num.lit _ p.tag) ih.2).congr
      intro u; simp only [select,valid]; split <;> rename_i h <;> simp [h]

theorem best_time (a : RowInput x s) (l h : Bool) :
    Num x (fun u => (best l h (s u)).fee) ∧ Num x (fun u => (best l h (s u)).tag) :=
  a.pick (ready l h)

end RowInput
end CubicHP.Ratio.Frontier.Interval.Opt
