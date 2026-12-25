module

public import CubicHP.TrackJoinSlot

/-! The join can be clipped after either the short or the long turn.
If the whole block survives, the last two ranks remain consecutive. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Slide Opt
noncomputable section

variable {d : Job}

theorem Skip.reset (p : d.Skip) (h : d.Core) (s : Short (entry d.atoms (d.op.width-1))) :
    d.localBoard.ResetEnd d.free := by
  rcases h.right_free with v|v
  · right
    have e := h.known.fragment.finish (by rw [Nat.zero_add,v])
    have r : d.tickAt d.a + d.localBoard.duration =
        start d.w d.o d.rev (d.base+d.op.width) := by
      rw [h.known.live.duration]
      simp [tickAt,tick,e.1,e.2.1,Slot.cost]
    rw [p.length] at v
    have u := p.width
    have l := h.known.limit
    have g : d.base + (d.op.width-1) < minority d.w-1 := by omega
    rw [d.atom_eq (by omega)] at s
    have x := (short_gap g d.o d.rev).mp (short_iff.mpr s)
    have a := p.time h (show d.width-1 < d.width by omega)
    rw [ite_eq_right (by omega : ¬d.width-1=0),
      show d.width-1+1=d.op.width-1 by omega] at a
    rw [show d.base+(d.op.width-1)+1=d.base+d.op.width by omega] at x
    change d.localBoard.duration = d.localBoard.time (d.width-1) + 2
    omega
  exact Or.inl v

theorem Known.quiet_tail {r k : ℕ} (h : d.Known r) (room : k ≤ d.width)
    (v : d.op.rule.direct = false) (m : d.op.rule.anchor < k) :
    (d.localBoard.tail k).charge = 0 := by
  have fixed : ∀ i, k ≤ i → i ≤ d.width → d.localBoard.due i = d.localBoard.due k := by
    intro i y
    induction i,y using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ i y ih =>
      intro j
      have a := h.only_main v (show i < d.width by omega) (by omega)
      rw [Board.part_charge _ (by omega)] at a
      have := h.live.ok.mono (show i ≤ i+1 by omega) j
      have := ih (by omega)
      omega
  change (d.localBoard.part k d.width).charge = 0
  rw [Board.part_charge _ room,fixed d.width room le_rfl,Nat.sub_self]

structure JoinFacts (d : Job) : Prop where
  skip : d.Skip
  room : 2 ≤ d.width
  first : entry d.stock d.base = 2
  cap : d.op.rule.gross = 2
  reset : d.localBoard.ResetEnd d.free
  zero : (d.localBoard.tail 2).charge = 0

theorem Core.join_facts (h : d.Core) (c : d.op.code = 2) : d.JoinFacts := by
  have f : d.op.rule.deleted = [1] ∧ d.op.rule.padLong = false ∧
      d.op.rule.anchor = 0 ∧ d.op.rule.direct = false ∧ d.op.rule.gross = 2 := by
    unfold Action.rule
    rw [c]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨u,w,m,v,g⟩ := f
  have s := h.known.special_rule c (by decide)
  change scan true [(· == 2),anyLetter] d.atoms at s
  obtain ⟨x,r,a,b,s⟩ := scan_cons s
  obtain ⟨y,q,k,_,s⟩ := scan_cons s
  obtain ⟨l,t⟩ := (reset_iff.mp (show Opt.reset q from s)).last_short
  have e := h.known.size
  rw [a,k] at e
  simp only [List.length_cons] at e
  have z : d.Skip := ⟨u,w,by omega⟩
  have room : 2 ≤ d.width := by
    rcases h.known.fragment.right with j|j
    · rw [z.length] at j; omega
    have := (h.known.primary h.main).2.2
    have := h.known.live.add_width
    omega
  refine ⟨z,room,?_,g,z.reset h ?_,?_⟩
  · have j := d.atom_eq (show 0 < d.op.width by omega)
    rw [Nat.add_zero,a] at j
    rw [← j]; exact beq_iff_eq.mp b
  · rw [a,k,entry,show d.op.width-1 = (q.length-1)+1+1 by omega]
    simpa only [entry,List.getElem?_cons_succ] using t
  exact h.known.quiet_tail room v (by omega)

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
