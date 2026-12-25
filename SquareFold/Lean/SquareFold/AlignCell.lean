module

public import SquareFold.AlignmentBridge

/-! Store the preceding run at each plain slot. An end insertion
can then use the doubly plain column immediately after its two
aligned runs. The order of the ordinary slots is unchanged. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

structure Ending (β : Type) where
  run : Run
  tip : β

inductive Cell (α β : Type) where
  | plain (center : α) (prior : Option (Ending β))
  | marked (center : α) (tip : β) (rank : ℕ)

namespace Cell

def slot : Cell α β → Slot α β
  | .plain x _ => ⟨x,none,0⟩
  | .marked x y i => ⟨x,some y,i⟩

def prior : Cell α β → Option Run
  | .plain _ e => e.map Ending.run
  | .marked .. => none

def lift (x : Slot α β) : Cell α β :=
  match x.partner with
  | none => .plain x.center none
  | some y => .marked x.center y x.rank

theorem lift_prior (x : Slot α β) : (lift x).prior = none := by
  unfold lift
  split <;> rfl

theorem marks_slot (L : List (α ⊕ β)) :
    ((marks L).map lift).map slot = marks L := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (marks L)]
  apply List.map_congr_left
  intro x hx
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [marks,List.getElem_map]
  rfl

theorem marks_prior (L : List (α ⊕ β)) :
    ((marks L).map lift).filterMap prior = [] := by
  rw [List.filterMap_map]
  generalize marks L = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filterMap_cons,Function.comp_apply,lift_prior]
    exact ih

end Cell

namespace Reading
variable (A : Reading α β)

def ending (p : Piece α β) : Option (Ending β) :=
  if h : 0 < (sizes A.single p).length then
    let pos : 0 < (ys p.run).length := by
      simp only [sizes,List.length_map,List.length_zip] at h
      omega
    some ⟨⟨sizes A.single p,A.flagged p,h⟩,(ys p.run).getLast (List.length_pos_iff.mp pos)⟩
  else none

theorem ending_run (p : Piece α β) :
    (A.ending p).map Ending.run = gather A.single A.flagged p := by
  unfold ending gather
  split <;> rfl

def part (p q : Piece α β) : List (Cell α β) :=
  .plain p.plain (A.ending q) :: (marks p.run).map Cell.lift

theorem part_slot (p q : Piece α β) : (A.part p q).map Cell.slot = columns p := by
  rw [part,List.map_cons,Cell.marks_slot]
  rfl

theorem part_prior (p q : Piece α β) :
    (A.part p q).filterMap Cell.prior = (gather A.single A.flagged q).toList := by
  rw [part,List.filterMap_cons,Cell.marks_prior,Cell.prior,ending_run]
  cases gather A.single A.flagged q <;> rfl

end Reading
end SquareFold.Alignment
