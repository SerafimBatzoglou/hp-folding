module

public import CubicHP.TrackPadReset

/-! Discharge tags 4, 121 and 144 including their optional dummy. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

namespace Job

def cornerTime (d : Job) (i : ℕ) := delayAt d.w d.o d.rev (d.base+i) 1

variable {d : Job} {i : ℕ}

theorem Known.only_main {r : ℕ} (v : d.Known r) (m : d.op.rule.direct = false)
    (l : i < d.width) (e : i ≠ d.op.rule.anchor) :
    (d.localBoard.part i (i+1)).charge = 0 := by
  rw [Known.gap_charge]
  by_contra! x
  rcases (v.paid l (Nat.pos_of_ne_zero x)).2 with ⟨_,q,_⟩|g
  · exact e q
  exact Bool.false_ne_true (m.symm.trans g.direct)

theorem Core.front_pad (h : d.Core) (c : d.FrontPad) :
    d.localBoard.Pad 0 (d.cornerTime 0) := by
  have s : d.Compact := by
    apply h.compact <;> unfold FrontPad at c
    · unfold Lead; omega
    unfold Long; omega
  obtain ⟨w,u,m,f,g,x,y⟩ := h.known.front_facts c
  have a := s.real_time h u (show 0 < d.op.width by omega)
  rw [Nat.add_zero,h.known.live.ok.first,Nat.add_zero] at a
  have b := s.real_time h u (show 1 < d.op.width by omega)
  have l := h.known.limit
  obtain ⟨z,p⟩ := bulk_detour (i := d.o) (j := d.rev)
    (show d.base < minority d.w-1 by omega) x
  have r := s.reset_clock h u (by rw [w]; exact y)
  rw [w] at r
  refine ⟨s.lower,?_,r,?_,?_,?_,le_trans h.known.gross g.le,?_⟩
  · change Board.Detour (delayAt d.w d.o d.rev d.base 1)
      (d.localBoard.time 1-d.localBoard.time 0)
    rw [h.known.live.ok.first,Nat.sub_zero,
        show d.localBoard.time 1 = start d.w d.o d.rev (d.base+1) -
          start d.w d.o d.rev d.base by omega]
    exact z
  · exact h.known.marker_H (Nat.zero_le _) (s.real h u (by omega : 0 < d.op.width)).2
  · rw [h.known.live.ok.first,Nat.zero_add]
    have k : d.cornerTime 0 ≤ d.localBoard.time 1 := by
      have := z.rest
      change delayAt d.w d.o d.rev d.base 1 ≤ _
      omega
    rw [h.known.hydro _ (le_trans k (h.known.live.ok.le h.positive le_rfl)),a]
    exact p
  · exact h.known.marker_H h.positive (s.real h u (by omega : 1 < d.op.width)).2
  intro j v e
  exact h.known.only_main f v (by rwa [m])

theorem Core.front_paid (h : d.Core) (c : d.FrontPad) :
    d.localBoard.Draw d.free (d.localBoard.pad 0 (d.cornerTime 0)) :=
  (h.front_pad c).paid h.known.live.ok

end Job

variable {U : Type} {x : U → Bits} {w : U → Word} {a z : U → ℕ}

theorem base_time (i : Input x w) (t v : Index) (o b : Bool) (m : Num x a) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).base) := by
  have p := (Opt.row_time i o (tableFor t v o).2.2).plan_time
    (tableFor t v o).1 (tableFor t v o).2.1
  exact width_time p (material_time i t v o b m).owner

theorem test_front : CanTest Job.FrontPad := by
  intro V y g j k i t v o b l n
  exact (test_code 4 i t v o b l n).or ((test_code 121 i t v o b l n).or
    (test_code 144 i t v o b l n))

theorem front_routes : CoreRoutes Job.FrontPad := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.pad 0 (d.cornerTime 0),?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have q := base_time (z := z) i t v o b m
    have d := delayAt_time i o (tableFor t v o).2.2 q (Num.lit _ 1)
    exact board.pad (Num.lit _ 0) d p
  intro w o b a z j h c
  exact h.front_paid c

def RemainingTiles := CoreRoutes fun d => d.Compact ∧ ¬d.FrontPad

theorem RemainingTiles.all (a : RemainingTiles) : CompactRoutes :=
  CoreRoutes.partition (P := Job.FrontPad) (A := Job.Compact) test_front front_routes a

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_front_suffice (a : LongRoutes) (b : RemainingTiles) : Target :=
  route_families_suffice a b.all

end
end CubicHP.Ratio
