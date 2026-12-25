module

public import CubicHP.Layout

/-! Strand words with the leading and trailing polar padding removed.
    Each gap lies strictly between the neighboring triples. -/
@[expose] public section
namespace CubicHP.Build
open Letter Spell

def gap (q : ℕ) : Word := P::P::dimers q [P]

def core : List ℕ → Word
  | [] => [H,H,H]
  | q::qs => [H,H,H] ++ gap q ++ core qs

theorem dimers_suffix (q : ℕ) (v w : Word) :
    dimers q (v ++ w) = dimers q v ++ w := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [dimers,ih,List.cons_append]

theorem through_core (l : List ℕ) (v : Word) :
    through l (P::H::H::H::v) = P::(core l ++ v) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [through,ih,core,List.append_assoc,List.append_assoc]
    rw [show P :: (core l ++ v) = [P] ++ (core l ++ v) from rfl,dimers_suffix]
    rfl

theorem gap_length (q : ℕ) : (gap q).length = 3+5*q := by
  simp only [gap,List.length_cons,dimers_length,List.length_nil]
  omega

theorem core_length (l : List ℕ) : (core l).length = span l + 3 := by
  have := through_length l [P,H,H,H]
  rw [through_core,List.append_nil] at this
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem core_join (l : List ℕ) (q : ℕ) (r : List ℕ) :
    core (l ++ q::r) = core l ++ gap q ++ core r := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,core,ih,List.append_assoc]

theorem core_reverse {l : List ℕ} (h : Plain l) : (core l).reverse = core l.reverse := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have eq : (gap q).reverse = gap q := by
      rcases h q (by simp) with rfl|rfl <;> rfl
    have tail : Plain l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [core,List.reverse_append,List.reverse_append,eq,ih tail,List.reverse_cons (a := q),core_join,
      List.append_assoc]
    rfl

end CubicHP.Build
