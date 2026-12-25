module

public import HP3D.ScoreTime

/-! Compute H-block boundaries on the original word. The final cut is
immediately after the last H, including when the last block is full. -/
@[expose] public section
namespace HP3D.Search
open FccHP Letter

def hyd (w : Word) := (hs w).card

@[simp] theorem hyd_H (w : Word) : hyd (H::w) = hyd w + 1 := by
  simp [hyd,h_tally,tally_cons,hydrophobic]
  simp [tally,hydrophobic,add_comm]

@[simp] theorem hyd_P (w : Word) : hyd (P::w) = hyd w := by
  simp [hyd,h_tally,tally_cons,hydrophobic]
  simp [tally,hydrophobic]

@[simp] theorem hyd_nil : hyd [] = 0 := by simp [hyd,h_tally,tally_nil]

@[simp] theorem hyd_pad (r : ℕ) : hyd (List.replicate r P) = 0 := by
  induction r with
  | zero => exact hyd_nil
  | succ r ih => rw [List.replicate_succ,hyd_P,ih]

theorem hyd_tail (a : Gaps) (r : ℕ) : hyd (core a ++ List.replicate r P) = a.length + 1 := by
  simpa [Shape.word,Shape.size,tails,hyd] using Shape.h_word (.chain 0 a r)

def cut (w : Word) (j : ℕ) :=
  ∑ i ∈ Finset.range w.length,
    if hyd (w.take (i+1)) ≤ j ∧ 0 < hyd (w.drop i) then 1 else 0

theorem cut_P (w : Word) (j : ℕ) :
    cut (P::w) j = cut w j + if 0 < hyd w then 1 else 0 := by
  unfold cut
  rw [List.length_cons,Finset.sum_range_succ']
  simp

theorem cut_H (w : Word) (j : ℕ) : cut (H::w) (j+1) = cut w j + 1 := by
  unfold cut
  rw [List.length_cons,Finset.sum_range_succ']
  simp

theorem cut_zero (w : Word) : cut (H::w) 0 = 0 := by
  unfold cut
  simp

theorem cut_pad (r j : ℕ) : cut (List.replicate r P) j = 0 := by
  induction r with
  | zero => simp [cut]
  | succ r ih => simp [List.replicate_succ,cut_P,ih]

theorem cut_left (l : ℕ) (w : Word) (j : ℕ) (h : 0 < hyd w) :
    cut (List.replicate l P ++ w) j = l + cut w j := by
  have hp (n : ℕ) : hyd (List.replicate n P ++ w) = hyd w := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,ih]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ,List.cons_append,cut_P,hp,ih,ite_eq_left h]
    omega

def offset (a : Gaps) (j : ℕ) := (body (a.take j)).length

theorem cut_core (a : Gaps) (r j : ℕ) :
    cut (core a ++ List.replicate r P) j = offset (a ++ [0]) j := by
  induction a generalizing j with
  | nil =>
    cases j with
    | zero => exact cut_zero _
    | succ j => simp [core,cut_H,cut_pad,offset,body]
  | cons k a ih =>
    cases j with
    | zero => exact cut_zero _
    | succ j =>
      rw [core,List.cons_append,List.append_assoc,cut_H,cut_left _ _ _
        (by rw [hyd_tail]; omega),ih]
      simp [offset,body]

theorem cut_chain (l : ℕ) (a : Gaps) (r j : ℕ) :
    cut (tails l (core a) r) j = l + offset (a ++ [0]) j := by
  rw [tails,cut_left _ _ _ (by rw [hyd_tail]; omega),cut_core]

end HP3D.Search

namespace HP3D.Cost
open FccHP
variable {U : Type} {x : U → Bits} {s : U → Word} {n : U → ℕ}

theorem Input.take (a : Input x s) (i : Num x n) :
    Input x (fun u => (s u).take (n u)) :=
  (Writes.take a i).congr fun _ => (List.map_take ..).symm

theorem Input.drop (a : Input x s) (i : Num x n) :
    Input x (fun u => (s u).drop (n u)) :=
  (Writes.drop a i).congr fun _ => (List.map_drop ..).symm

theorem Input.cut (a : Input x s) (i : Num x n) :
    Num x (fun u => Search.cut (s u) (n u)) := by
  unfold Search.cut
  apply a.len.sum
  intro V g y j src ix
  have v := a.via g src
  exact (((v.take ix.succ).hydro.cmp (i.via g src)).and
    ((Num.lit _ 0).lt (v.drop ix).hydro)).cond (Num.lit _ 1) (Num.lit _ 0)

end HP3D.Cost
