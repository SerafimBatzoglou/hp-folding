module

public import CubicHP.TrackContactClock

/-! Tags 100, 101 and 161 all delete the first internal marker
and use the first two intervening H's of the second gap. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit.Job
open Opt Slide
noncomputable section

def exchangePlan (d : Job) :=
  Board.exchange (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2)

variable {d : Job}

theorem Known.label_one {r i : ℕ} (h : d.Known r) (b : 8 < d.op.code)
    (l : i < d.op.width) (m : entry (masks d.op.code) i = 2) :
    d.letterAt i = 1 := by
  have v := h.hit b l
  rw [m] at v
  have t : ∀ i : Fin 19, Hit 2 i.val → i.val = 1 := by unfold Hit; decide
  exact t ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ v

theorem Core.exchange_facts (h : d.Core) (p : d.op.code ∈ [100,101,161]) :
    d.TurnReset ∧ d.letterAt 1 ∈ [3,13] ∧ d.op.rule.gross = 4 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  have b : 8 < d.op.code := by omega
  have z : (masks d.op.code).length = 3 ∧ entry (masks d.op.code) 1 = 8200 ∧
      (d.op.rule.padLong = true ∨ entry (masks d.op.code) 2 = 2) ∧
      d.op.rule.deleted = [1] ∧ d.op.rule.direct = false ∧ d.op.rule.gross = 4 := by
    unfold Action.rule
    rcases p with k|k|k <;> rw [k] <;> decide +kernel
  obtain ⟨w,m,u,x,v,g⟩ := z
  rw [h.known.mask_size b] at w
  have a := h.known.hit b (show 1 < d.op.width by omega)
  rw [m] at a
  have t : ∀ i : Fin 19, Hit 8200 i.val → i.val ∈ [3,13] := by unfold Hit; decide
  exact ⟨⟨w,x,v,u.imp_right (h.known.label_one b (by omega))⟩,
    t ⟨_,Nat.lt_succ_of_le (row_small d.w d.o d.rev _)⟩ a,g⟩

theorem Tile.exchange_paid (s : d.Tile) (h : d.Core) (p : d.op.code ∈ [100,101,161]) :
    d.localBoard.Draw d.free (d.localBoard.finish d.exchangePlan false) := by
  obtain ⟨v,q,g⟩ := h.exchange_facts p
  have w := v.size
  obtain ⟨l,e,f,a,b,r⟩ := s.turn_marks h w
  have z : InteriorHit (d.letterAt 1) ∧ d.letterAt 1 ∈ [3,5,13,15,17,18] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with q|q <;> rw [q] <;> decide
  have x := s.compact.first_hit h (by omega : 1 < d.op.width) z.1
  obtain ⟨y,u⟩ := s.compact.second_hit h (by omega : 1 < d.op.width) z.2
  have k : Board.Exchange (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2) :=
    ⟨l,e,x.enter,x.odd,u,y.odd,y.exit,f⟩
  exact k.turn.paid h.known.live.ok (s.reset_two h v)
    (k.wins a b x.letter y.letter r (le_trans s.compact.charge g.le))

end
end CubicHP.Ratio.Frontier.Interval.Edit.Job
