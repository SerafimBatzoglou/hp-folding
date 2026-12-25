module

public import SquareFold.SwitchShift

/-! Recover the ranked singleton indicators used in the rebate
calculation from the actual marked slots of each token row. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

abbrev Stamp := Bool × ℕ

def stamp (single : β → Bool) (x : Slot α β) : Option Stamp :=
  x.partner.map fun y => (single y,x.rank)

def tags (r : Run) := r.singles.zipIdx 1

def sizes (single : β → Bool) (p : Piece α β) :=
  ((xs p.run).zip (ys p.run)).map fun z => single z.2

def gather (single : β → Bool) (flag : Piece α β → Bool) (p : Piece α β) : Option Run :=
  if h : 0 < (sizes single p).length then some ⟨sizes single p,flag p,h⟩ else none

def groups (single : β → Bool) (flag : Piece α β → Bool) (L : List (α ⊕ β)) :=
  (pieces L).filterMap (gather single flag)

theorem slot_marks (single : β → Bool) (p : Piece α β) :
    (columns p).filterMap (stamp single) = (sizes single p).zipIdx 1 := by
  change (marks p.run).filterMap (stamp single) = _
  rw [marks,List.filterMap_map,sizes,List.zipIdx_map]
  exact congrFun (List.filterMap_eq_map (f := fun z : (α × β) × ℕ => (single z.1.2,z.2))) _

theorem collect_tags (single : β → Bool) (flag : Piece α β → Bool) (ps : List (Piece α β)) :
    (ps.flatMap columns).filterMap (stamp single) =
      (ps.filterMap (gather single flag)).flatMap tags := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.filterMap_append,slot_marks,ih,List.filterMap_cons,gather]
    by_cases h : 0 < (sizes single p).length
    · rw [dite_eq_left h]; rfl
    rw [dite_eq_right h]
    have e := List.length_eq_zero_iff.mp (by omega : (sizes single p).length=0)
    rw [e]
    rfl

theorem grouped (single : β → Bool) (flag : Piece α β → Bool) (L : List (α ⊕ β)) :
    (row L).filterMap (stamp single) = (groups single flag L).flatMap tags :=
  collect_tags _ _ _

theorem tally_flat {A : Type} (L : List A) (s : A → List β) (f : β → ℤ) :
    tally (L.flatMap s) f = tally L (fun a => tally (s a) f) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,tally_append,ih]
    rfl

def saving (u : Bool) (x y : Stamp) : ℤ :=
  if supplies u x.2 y.2 then (if x.1 then 1 else 0) else (if y.1 then 1 else 0)

def refund (u : Bool) (x y : Run) := rebate u x.singles y.singles

def extra (u : Bool) (x y : Run) := recovery u x.flag y.flag x.singles.length y.singles.length

theorem refund_sum (u : Bool) (A B : List Run) :
    cross (A.flatMap tags) (B.flatMap tags) (saving u) = cross A B (refund u) := by
  rw [cross,tally_flat,cross]
  congr 1
  funext x
  simp only [tally_flat]
  exact tally_swap (tags x) B (fun i y => tally (tags y) (saving u i))

end SquareFold.Alignment
