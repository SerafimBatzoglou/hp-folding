module

public import CubicHP.StackGraphRecovery

/-! Unary tables of varying length. Sum any initial segment and evaluate the natural pairing function. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape} {n m : U → ℕ}

theorem Count.pairNat (a : Count k x n) (b : Count k x m) :
    Count k x (fun u => Nat.pair (n u) (m u)) := by
  apply (Count.choose (a.succ.le b) ((b.mul b).add a) (((a.mul a).add a).add b)).congr
  intro u
  simp only [Nat.pair,decide_eq_true_eq,Nat.succ_le_iff]

def Counts (k : U → R) (x : U → Tape) (v : ∀ u, Fin (n u) → ℕ) :=
  Table k x (fun u => List.ofFn fun i => unary (v u i))

variable {v : ∀ u, Fin (n u) → ℕ}

theorem Counts.len (a : Counts k x v) : Count k x n := Table.ofFn_len a

theorem Counts.get (a : Counts k x v) (i : ∀ u, Fin (n u))
    (b : Count k x (fun u => (i u).val)) :
    Count k x (fun u => v u (i u)) := Table.get a i b

theorem Counts.take {W : Type} (a : Counts k x v) {z : W → Tape} (f : W → U)
    (h : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Counts (fun w => k (f w)) z (fun w => v (f w)) := h.trans (Fast.pull a f)

theorem Counts.sum (a : Counts k x v) :
    Count k x (fun u => ∑ i, v u i) := by
  apply (Count.len (Table.joined a)).congr
  intro u
  simp only [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,unary_length]

def offset {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :=
  ∑ j : Fin i.val, w (Fin.castLE i.isLt.le j)

theorem Counts.offset (a : Counts k x v) (i : ∀ u, Fin (n u))
    (b : Count k x (fun u => (i u).val)) :
    Count k x (fun u => Stack.offset (v u) (i u)) := by
  apply Counts.sum (v := fun u (j : Fin (i u).val) => v u (Fin.castLE (i u).isLt.le j))
  apply Table.ofFn b
  intro W f z j src idx
  exact (a.take f src).get (fun t => Fin.castLE (i (f t)).isLt.le (j t)) idx

end CubicHP.Machine.Stack
