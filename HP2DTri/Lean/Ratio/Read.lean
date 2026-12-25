module
public import Ratio.Digits
public import Ratio.Reversal

/-! Locating successive H's by a polynomial-time prefix count. The
rank at position i is the number of H letters strictly before it. -/
@[expose] public section
namespace Ratio.Cost
open Letter Machine.Stack

abbrev rank (w : Word) (i : ℕ) := (w.take i).count H

def stop (w : Word) (k : ℕ) :=
  ∑ i ∈ Finset.range w.length, if rank w i ≤ k then 1 else 0

theorem rank_sum (w : Word) (n : ℕ) :
    rank w n = ∑ i ∈ Finset.range n, if w[i]? = some H then 1 else 0 := by
  induction n generalizing w with
  | zero => simp [rank]
  | succ n ih =>
    cases w with
    | nil => simp [rank]
    | cons a w =>
      rw [Finset.sum_range_succ']
      cases a <;> simp [rank,← ih w]

theorem stop_p (w : Word) (k : ℕ) : stop (P::w) k = stop w k + 1 := by
  unfold stop
  rw [List.length_cons,Finset.sum_range_succ']
  simp [rank]

theorem stop_zero (w : Word) : stop (H::w) 0 = 1 := by
  unfold stop
  rw [List.length_cons,Finset.sum_range_succ']
  simp [rank]

theorem stop_succ (w : Word) (k : ℕ) : stop (H::w) (k+1) = stop w k + 1 := by
  unfold stop
  rw [List.length_cons,Finset.sum_range_succ']
  simp [rank]

theorem stop_polar (w : Word) (l k : ℕ) : stop (polar l w) k = l + stop w k := by
  induction l with
  | zero => simp [polar]
  | succ n ih => rw [polar,stop_p,ih]; omega

theorem stop_first (l r : ℕ) (ns : List ℕ) : stop (spell l ns r) 0 = l+1 := by
  rw [spell,stop_polar,stop_zero]

theorem stop_next (l n r k : ℕ) (ns : List ℕ) :
    stop (spell l (n::ns) r) (k+1) = l + (stop (spell n ns r) k + 1) := by
  rw [spell,stop_polar,stop_succ]
  rfl

theorem stop_last (l r : ℕ) (ns : List ℕ) :
    stop (spell l ns r) ns.length + r = (spell l ns r).length := by
  induction ns generalizing l with
  | nil => rw [List.length_nil,stop_first]; simp [spell,after]; omega
  | cons n ns ih =>
    rw [List.length_cons,stop_next,spell_cons,List.length_append,polar_length]
    have := ih n
    rw [List.length_singleton]
    omega

theorem stop_gap (l r : ℕ) (ns : List ℕ) (k : ℕ) (h : k < ns.length) :
    stop (spell l ns r) (k+1) = stop (spell l ns r) k + ns[k] + 1 := by
  induction ns generalizing l k with
  | nil => contradiction
  | cons n ns ih =>
    cases k with
    | zero =>
      rw [stop_next,stop_first,stop_first,List.getElem_cons_zero]
      omega
    | succ k =>
      rw [stop_next,stop_next,List.getElem_cons_succ]
      have := ih n k (by simpa using h)
      omega

variable {U V : Type} {x : U → Bits} {y : V → Bits} {w : U → Word} {k : U → ℕ}

def Reads (x : U → Bits) (w : U → Word) := Writes x (fun u => letters (w u))

theorem Reads.via (a : Reads x w) (g : V → U) (s : Writes y (fun v => x (g v))) :
    Reads y (fun v => w (g v)) := s.trans (Fast.pull a g)

theorem Reads.len (a : Reads x w) : Num x (fun u => (w u).length) :=
  (Writes.len a).congr fun _ => letters_length _

theorem Reads.h (a : Reads x w) (b : Num x k) :
    Test x (fun u => (w u)[k u]? = some H) := by
  apply (Writes.bit a b true).iff
  intro u
  simp [letters,Option.map_eq_some_iff]

theorem Reads.rankTime (a : Reads x w) (b : Num x k) : Num x (fun u => rank (w u) (k u)) := by
  simp_rw [rank_sum]
  refine Num.sum b (f := fun u i => if (w u)[i]? = some H then 1 else 0) ?_
  intro V g y j src ix
  exact ((a.via g src).h ix).cond (.lit _ 1) (.lit _ 0)

theorem Reads.count (a : Reads x w) : Num x (fun u => (w u).count H) :=
  (a.rankTime a.len).congr fun _ => by simp [rank]

theorem Reads.stopTime (a : Reads x w) (b : Num x k) : Num x (fun u => stop (w u) (k u)) := by
  unfold stop
  refine Num.sum a.len (f := fun u i => if rank (w u) i ≤ k u then 1 else 0) ?_
  intro V g y j src ix
  exact (((a.via g src).rankTime ix).cmp (b.via g src)).cond (.lit _ 1) (.lit _ 0)

end Ratio.Cost
