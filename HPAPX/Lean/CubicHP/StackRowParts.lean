module

public import CubicHP.StackRowLists

/-! Take prefixes, suffixes and reversals directly on the binary representation of record tables. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

variable {l : U → List Tape} {n : U → ℕ}

theorem Table.take (h : Table k x l) (b : Count k x n) :
    Table k x (fun u => (l u).take (n u)) := by
  apply Table.build
  · apply (Count.choose (b.le h.len) b h.len).congr
    intro u
    simp only [List.length_take,decide_eq_true_eq,min_def]
  intro W f z j src idx
  apply ((Table.trans src (h.pull f)).read idx).congr
  intro w
  have e := (j w).isLt
  simp only [List.length_take,lt_min_iff] at e
  rw [List.getElem?_eq_getElem e.2,Option.getD_some,List.getElem_take]

theorem Table.drop (h : Table k x l) (b : Count k x n) :
    Table k x (fun u => (l u).drop (n u)) := by
  apply Table.build ((h.len.sub b).congr fun _ => List.length_drop.symm)
  intro W f z j src idx
  apply ((Table.trans src (h.pull f)).read (Count.add (src.trans (b.pull f)) idx)).congr
  intro w
  have e := (j w).isLt
  simp only [List.length_drop] at e
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some,List.getElem_drop]

theorem Table.reverse (h : Table k x l) :
    Table k x (fun u => (l u).reverse) := by
  apply Table.build (h.len.congr fun _ => List.length_reverse.symm)
  intro W f z j src idx
  have t := Table.trans src (h.pull f)
  apply (t.read (t.len.pred.sub idx)).congr
  intro w
  have e := (j w).isLt
  simp only [List.length_reverse] at e
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some,List.getElem_reverse]

end CubicHP.Machine.Stack
