module

public import CubicHP.StackOccurrenceCycle

/-! All coordinates for a choice, satisfying alternative or filler triple. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Forms

open Amplify Clause Constraint
variable {U R : Type} {k : U → R} {x : U → Tape}
    {l m : U → ℕ} {F : ∀ u, Formula (l u) (m u)}

variable {o : ∀ u, Occ (l u)} {b j : U → Bit}

def coord {n m : ℕ} (f : Formula n m) (a : Token n) (d : Fin 3) : Fin (Clause.size n) :=
  if d = 0 then Clause.rows (Clause.first a) else if d = 1 then Clause.rows (Clause.second (cycle f) a)
    else alts (third f a)

theorem alt (idx : Count k x (fun u => (Edges.index (o u)).val)) (r : Selects k x b) :
    Count k x (fun u => (alts (o u,b u)).val) :=
  (r.value Fin.val).add ((Count.const _ _ 2).mul idx)

theorem Ready.column (h : Ready k x F) (idx : Count k x (fun u => (Edges.index (o u)).val)) :
    Count k x (fun u => (o u).1.val) ∧ Selects k x (fun u => (F u).sign (o u)) := by
  obtain ⟨r,c⟩ := Positions.unpack (p := fun u => problem (F u) (h.pos u)) (o := o) idx
  have s := (h.get U id x (fun u => (o u).1) (Fast.refl k x) r).2
  exact ⟨r,(s.pair c).map (fun z => z.1 z.2)⟩

theorem Ready.choice (h : Ready k x F)
    (idx : Count k x (fun u => (Edges.index (o u)).val)) (r : Selects k x b) (d : Fin 3) :
    Count k x (fun u => (coord (F u) (.choice (o u) (b u)) d).val) := by
  fin_cases d
  · exact idx
  · have q := h.rotate (o := o) idx
    exact r (fun u a => unary (Edges.index (Clause.step (cycle (F u)) (o u) a)).val)
      (fun a => by
        fin_cases a
        · exact q
        · exact idx)
  · exact alt (o := o) idx (r.map neg)

theorem Ready.extra (h : Ready k x F)
    (idx : Count k x (fun u => (Edges.index (o u)).val)) {c : U → Fin 3} (s : Selects k x c) :
    Count k x (fun u => (rows (.inr ((o u).1,c u))).val) := by
  have row := (h.column (o := o) idx).1
  exact (h.len.mul (.const _ _ 3)).add ((s.value Fin.val).add ((Count.const _ _ 3).mul row))

theorem Ready.special (h : Ready k x F)
    (idx : Count k x (fun u => (Edges.index (o u)).val)) (d : Fin 3) :
    Count k x (fun u => (coord (F u) (.special (o u)) d).val) := by
  have a := h.extra (o := o) idx (Selects.const k x 0)
  fin_cases d
  · exact a
  · exact a
  · exact alt (o := o) idx (h.column (o := o) idx).2

theorem Ready.spare (h : Ready k x F)
    (idx : Count k x (fun u => (Edges.index (o u)).val))
    (r : Selects k x b) (s : Selects k x j) (d : Fin 3) :
    Count k x (fun u => (coord (F u) (.spare (o u) (b u) (j u)) d).val) := by
  have a := h.extra (o := o) idx (s.map fill)
  fin_cases d
  · exact a
  · exact a
  · exact alt (o := o) idx r

end CubicHP.Machine.Stack.Forms
