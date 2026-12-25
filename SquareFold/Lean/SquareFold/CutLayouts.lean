module

public import SquareFold.CutDirected
public import SquareFold.MixedLayout
public import SquareFold.PriorLayout

/-! Strengthening of PriorLayout, MixedLayout with monotone arms. -/
@[expose] public section
open SquareFold.Sweep

namespace SquareFold.Prior
open SquareHP
open Drawing (Starts mode)
open SquareFold.Directed (PositiveTails Path FeedStep path_mode SummitFront start_run_up)
open Drawing.Opening (loss)
open Replay (Feed Record total)

variable {w : Word} {t : Finset (Idx w)} {K C : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m : ℕ} {r : Record}

theorem Layout.front_up (h : Layout t K bs C W) (q : Path bs m r) :
    Nonempty (SummitFront t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p a =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        start_run_up p (positive_tails a) use cov
  | @next bs C W b d e p step _ ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih prev
      rw [path_mode prev] at use
      have result := old.run step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.bound_up (h : Layout t K bs C W) :
    ∃ f : Slim w, total bs+K-loss C ≤ 2*(paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := Bank.closed h.legal
  obtain ⟨p⟩ := h.front_up q
  obtain ⟨f,a⟩ := p.finish
  exact ⟨f,by omega⟩

end SquareFold.Prior

namespace SquareFold.Mixed
open SquareHP
open Drawing (Starts mode)
open SquareFold.Directed (PositiveTails Path FeedStep path_mode SummitFront start_run_up)
open Drawing.Opening (loss)
open Replay (Feed Record total)

variable {w : Word} {t : Finset (Idx w)} {K C : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m : ℕ} {r : Record}

theorem Layout.front_up (h : Layout t K bs C W) (q : Path bs m r) :
    Nonempty (SummitFront t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p a =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        start_run_up p (positive_tails a) use cov
  | @next bs C W b d e p step _ ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih prev
      rw [path_mode prev] at use
      have result := old.run step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.bound_up (h : Layout t K bs C W) :
    ∃ f : Slim w, total bs+K-loss C ≤ 2*(paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := Bank.closed h.legal
  obtain ⟨p⟩ := h.front_up q
  obtain ⟨f,a⟩ := p.finish
  exact ⟨f,by omega⟩

end SquareFold.Mixed
