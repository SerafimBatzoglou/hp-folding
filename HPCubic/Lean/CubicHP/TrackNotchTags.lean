module

public import CubicHP.TrackNotchClock

/-! Check the early, late and two short-notch masks. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Opt Slide
noncomputable section

def notches := [155,156,159,160]

def notchCheck (k : ℕ) :=
  let r := recipe k
  let ms := masks k
  let early := decide (k = 155 ∨ k = 159)
  let strong := decide (k = 155 ∨ k = 156)
  8 < k ∧ ms.length = 5 ∧ r.deleted = [1,2,3] ∧ r.padLong = false ∧
    entry ms 1 = 2 ∧ entry ms 4 = 2 ∧ r.gross = 5+2*strong.toNat ∧
    (early → entry ms 3 = 2 ∧ (strong →
      Only (entry ms 2) Immediate ∧ Only (entry ms 2) (fun i => ¬short i))) ∧
    (early = false → entry ms 2 = 2 ∧ (strong → Only (entry ms 3) Outgoing))

instance (k : ℕ) : Decidable (notchCheck k) := by
  unfold notchCheck; dsimp only; infer_instance

theorem notch_masks : notches.all (fun k => decide (notchCheck k)) := by decide +kernel

theorem Job.Tile.notch_paid {d : Job} (s : d.Tile) (h : d.Core) (k : d.op.code ∈ notches) :
    d.localBoard.Draw d.free (Board.notch (d.elapsed 1) (d.elapsed 3) (d.elapsed 4)) := by
  have t : notchCheck d.op.code := of_decide_eq_true (List.all_eq_true.mp notch_masks _ k)
  unfold notchCheck at t
  dsimp only at t
  obtain ⟨b,w,u,p,a,z,g,l,r⟩ := t
  rw [h.known.mask_size b] at w
  refine s.notch_draw h (early := decide (d.op.code = 155 ∨ d.op.code = 159))
    (strong := decide (d.op.code = 155 ∨ d.op.code = 156))
    ⟨w,u,p,h.known.label_one b (by omega) a,h.known.label_one b (by omega) z,g,?_,?_⟩
  · intro e
    exact ⟨h.known.label_one b (by omega) (l e).1,fun f =>
      ⟨h.known.only b (by omega) ((l e).2 f).1,
       h.known.only (P := fun i => ¬short i) b (by omega) ((l e).2 f).2⟩⟩
  intro e
  exact ⟨h.known.label_one b (by omega) (r e).1,
    fun f => h.known.only b (by omega) ((r e).2 f)⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit
