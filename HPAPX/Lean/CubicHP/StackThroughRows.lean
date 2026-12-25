module

public import CubicHP.StackStrandRows

/-! Generate exactly the P-capped triples and the prescribed number of dimers. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

open Letter Walks

theorem join_letters (w v : Word) : letters (w ++ v) = letters w ++ letters v := by
  simp [letters,Direction.bits,binary]

theorem dimers_append (n : ℕ) (v : Word) :
    dimers n v = dimers n [] ++ v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dimers,ih,List.cons_append]

theorem copies (n : ℕ) :
    (List.replicate n (letters [P,H,H,P,P])).flatten = letters (dimers n []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,← join_letters]; rfl

theorem dimersFast {n : U → ℕ} (a : Count k x n) :
    Fast k x (fun u => letters (dimers (n u) [])) := by
  have r := Table.ofFn (y := fun _ _ => letters [P,H,H,P,P]) a
    (fun _ _ _ _ _ _ => Fast.const _ _ _)
  apply r.joined.congr
  intro u
  rw [List.ofFn_const,copies]

def triplet (q : ℕ) := letters [P,H,H,H,P,P] ++ letters (dimers q [])

theorem flat (l : List ℕ) (v : Word) :
    (l.map triplet).flatten ++ letters v = letters (through l v) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons,List.flatten_cons,List.append_assoc,ih,triplet,List.append_assoc,
      ← join_letters,← dimers_append,← join_letters]
    rfl

theorem throughFast {l : U → List ℕ} {v : U → Word} (h : Series k x l)
    (a : Fast k x (fun u => letters (v u))) :
    Fast k x (fun u => letters (through (l u) (v u))) := by
  have r := Table.change h triplet (fun _ _ _ _ p =>
    (Fast.const _ _ (letters [P,H,H,H,P,P])).append (dimersFast p))
  exact (r.joined.append a).congr fun _ => flat _ _

theorem spanFast {l : U → List ℕ} (h : Series k x l) :
    Count k x (fun u => span (l u)) :=
  (word_size (throughFast (v := fun _ => []) h (Fast.const _ _ _))).congr fun u =>
    by simp [through_length]

end CubicHP.Machine.Stack.Weave
