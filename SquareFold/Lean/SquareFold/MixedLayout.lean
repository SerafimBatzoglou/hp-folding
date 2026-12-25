module

public import SquareFold.DirectedLayout
public import SquareFold.MixedBank

/-! Interpret the singleton bit independently of the chosen geometric
path. The actual steps and closing loss use the Directed decoder. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Drawing (Starts mode)
open SquareFold.Directed (PositiveTails Path FeedStep path_mode Front start_run)
open Drawing.Opening (loss)
open Replay (Feed Record total)

def used : List Feed → Bool
  | [] => false
  | f::fs => seen (used fs) f

theorem positive_tails {b : Feed} (a : b ∈ inputs 3 false) : PositiveTails b := by
  exact Directed.positive_tails a

variable {w : Word} {t : Finset (Idx w)} {K C : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m : ℕ} {r : Record}

inductive Layout {w : Word} (t : Finset (Idx w)) (K : ℤ) :
    List Feed → ℤ → (ℤ → Prop) → Prop where
  | first {b C W : _} (a : Starts t b C K W) (allowed : b ∈ inputs 3 false) : Layout t K [b] C W
  | next {bs C W b d e : _} (p : Layout t K bs C W) (q : FeedStep (mode bs) b C d e W)
      (allowed : b ∈ inputs (mode bs) (used bs)) :
      Layout t K (b::bs) (C-d-e) (fun i => W (d+i))

theorem Layout.legal (h : Layout t K bs C W) : Legal bs (mode bs) (used bs) := by
  induction h with
  | first _ a => exact .add .nil a
  | next _ _ a ih => exact .add ih a

theorem Layout.front (h : Layout t K bs C W) (q : Path bs m r) :
    Nonempty (Front t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p a =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        start_run p (positive_tails a) use cov
  | @next bs C W b d e p step _ ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih prev
      rw [path_mode prev] at use
      have result := old.run step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.bound (h : Layout t K bs C W) :
    ∃ f : Fold w, total bs+K-loss C ≤ 2*(paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := Bank.closed h.legal
  obtain ⟨p⟩ := h.front q
  obtain ⟨f,a⟩ := p.finish
  exact ⟨f,by omega⟩

end SquareFold.Mixed
