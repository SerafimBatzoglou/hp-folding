module

public import CubicHP.TrackBatch

/-! State the positive-block problem using its actual owner and
traceback record. Recover the record using the positive anchor. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide Bands
noncomputable section

structure Job where
  w : Word
  t : Index
  v : Index
  o : Bool
  b : Bool
  a : ℕ
  z : ℕ

namespace Job
def c (d : Job) := chosen d.w d.t d.v
def n (d : Job) := d.c.n
def table (d : Job) := tableFor d.t d.v d.o
def rev (d : Job) := d.table.2.2
def stock (d : Job) := row d.w d.o d.rev
def moves (d : Job) := plan d.table.1 d.table.2.1 d.stock
def items (d : Job) := originals d.w d.t d.v d.o
def mark (d : Job) := material d.w d.t d.v d.o d.b
def owner (d : Job) := (d.mark d.a).owner
def op (d : Job) := issued d.stock d.moves d.owner
def base (d : Job) := prefixWidth d.moves d.owner
def group (d : Job) := d.op.slots d.base d.owner
def whole (d : Job) := sheet d.w d.t d.v d.o d.b
def localBoard (d : Job) := d.whole.part d.a d.z
def free (d : Job) := d.whole.terminal true d.z
def width (d : Job) := d.z-d.a

structure Live (d : Job) : Prop where
  use : useCut d.w d.t d.v
  block : d.whole.Block (splitAt d.w d.t d.v d.o d.b) d.a d.z
  active : 0 < d.localBoard.charge

variable {d : Job} {p : Slot} {i : ℕ}

theorem items_eq (d : Job) : d.items = generate (issue d.stock d.moves) 0 0 := rfl

theorem group_eq (d : Job) : d.group = batch d.stock d.moves 0 0 d.owner := by
  simp only [group,op,base,batch,Nat.zero_add]

theorem group_owner (m : p ∈ d.group) : p.owner = d.owner := Action.owner m

namespace Live
variable (h : d.Live)
include h

theorem endpoints : d.a < d.z ∧ d.z < d.n := by
  have a := h.block.lt
  have b : d.z ≤ d.n-1 := h.block.bound
  omega

theorem ok : d.localBoard.OK :=
  ((chosen_ok h.use).board_ok d.o d.b).part h.block.lt.le h.block.bound

theorem owned (l : d.a ≤ i) (r : i < d.z) : (d.mark i).owner = d.owner :=
  one_owner h.block l r

theorem before_end : d.owner < d.moves.length := by
  obtain ⟨r,_,_,_,v,e,p⟩ := anchor h.block h.active
  have m : d.mark r ∈ d.items := h.use.in_row d.o d.b (by omega)
  rw [items_eq] at m
  have l := bonus_owner m p
  rw [issue_length,Nat.zero_add] at l
  exact lt_of_eq_of_lt e.symm l

theorem batch_ok : Batch d.table.1 d.table.2.1 d.stock d.moves 0 0 d.owner :=
  batch_valid (follows _ _ _) h.before_end _ _

theorem first_in : d.mark d.a ∈ d.group := by
  have m : d.mark d.a ∈ d.items := h.use.in_row d.o d.b (h.endpoints.1.trans h.endpoints.2)
  rw [items_eq] at m
  rw [group_eq]
  exact owned_mem h.before_end m (Nat.zero_add _).symm

theorem locate : ∃ k credit, (∀ r < d.group.length, d.items[k+r]? = d.group[r]?) ∧
    d.items[k+d.group.length]? = some ⟨d.base+d.op.width,d.owner+1,false,credit⟩ := by
  obtain ⟨k,e,r,f⟩ := h.batch_ok.segment
  rw [group_eq,items_eq]
  exact ⟨k,r,e,by simpa only [base,op,Nat.zero_add] using f⟩

theorem left_boundary (l : 0 < d.a) : (d.mark (d.a-1)).owner ≠ d.owner := by
  have v := h.block.first
  have m := h.block.lt
  have z := h.block.bound
  rcases v with e|e|e
  · omega
  · omega
  exact of_decide_eq_true e

theorem right_boundary (l : d.z < d.n-1) : (d.mark d.z).owner ≠ d.owner := by
  have v := h.block.last
  have m := h.block.lt
  rcases v with e|e|e
  · omega
  · exact False.elim (l.ne e)
  have y : (d.mark (d.z-1)).owner ≠ (d.mark d.z).owner := of_decide_eq_true e
  rwa [h.owned (by omega : d.a ≤ d.z-1) (by omega),ne_comm] at y

end Live
end Job
end
end CubicHP.Ratio.Frontier.Interval.Edit
