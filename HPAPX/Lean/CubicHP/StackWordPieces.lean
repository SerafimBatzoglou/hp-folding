module

public import CubicHP.StackStrandCaps

/-! Split the single physical word into one piece per strand, with one-step lookahead. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks
variable {g m : U → ℕ} {l : U → List Strand} {s : U → Strand} {n : U → ℕ}

def pieces (g m : ℕ) : List Strand → List Tape
  | [] => []
  | t::ts => letters (through t.gates (cap g m t ts.head?)) :: pieces g m ts

theorem size (g m : ℕ) (l : List Strand) : (pieces g m l).length = l.length := by
  induction l <;> simp_all [pieces]

theorem piece (g m : ℕ) (l : List Strand) (i : ℕ) (h : i < (pieces g m l).length) :
    (pieces g m l)[i] = letters (through (l[i]'(by rwa [size] at h)).gates
      (cap g m (l[i]'(by rwa [size] at h)) l[i+1]?)) := by
  induction l generalizing i with
  | nil => simp [pieces] at h
  | cons t ts ih =>
    cases i with
    | zero => cases ts <;> rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem through_append (l : List ℕ) (v w : Word) :
    through l (v ++ w) = through l v ++ w := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [through,ih,List.cons_append]
    rw [dimers_append q (_ ++ w),dimers_append q (through l v),List.append_assoc]

theorem compiled (g m : ℕ) (t : Strand) (ts : List Strand) :
    (pieces g m (t::ts)).flatten = letters (Spell.emit g m t ts) := by
  induction ts generalizing t with
  | nil => rw [pieces,pieces,List.flatten_cons,List.flatten_nil,List.append_nil]; rfl
  | cons v vs ih =>
    rw [pieces,List.flatten_cons,ih,← join_letters,← through_append, List.head?_cons,cap,
      List.append_assoc]
    rfl

theorem pieceTable (a : Count k x g) (b : Count k x m)
    (h : Table k x (fun u => (l u).map strand)) :
    Table k x (fun u => pieces (g u) (m u) (l u)) := by
  apply Table.build (h.rows.congr fun _ => (size ..).symm)
  intro W f z j src idx
  have q := Table.trans src (h.pull f)
  have lt (w : W) : (j w).val < (l (f w)).length := by simpa only [size] using (j w).isLt
  let t := fun w => (l (f w))[(j w).val]'(lt w)
  have r : Fast _ _ (fun w => strand (t w)) := q.row idx lt
  have ender := capFast (s := t) (src.trans (a.pull f)) (src.trans (b.pull f)) r q idx.succ
  apply (throughFast (l := fun w => (t w).gates) r.second ender).congr
  intro w
  exact (piece _ _ _ _ (j w).isLt).symm

end CubicHP.Machine.Stack.Weave
