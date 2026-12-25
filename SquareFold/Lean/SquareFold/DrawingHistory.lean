module

public import SquareFold.DrawingInitial
public import SquareFold.ReplaySchedule

/-! A placement lists actual times of selected H sites, independently
of which path through the two insertion tables is selected. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP
open Replay (Feed Record Path Schedule total)
open Opening (loss)

def mode : List Feed → ℕ
  | [] => 3
  | b::_ => b.mode

inductive Layout {w : Word} (t : Finset (Idx w)) (K : ℤ) :
    List Feed → ℤ → (ℤ → Prop) → Prop where
  | first {b C W} (a : Starts t b C K W) : Layout t K [b] C W
  | next {bs C W b d e} (p : Layout t K bs C W) (q : FeedStep (mode bs) b C d e W) :
      Layout t K (b::bs) (C-d-e) (fun i => W (d+i))

variable {w : Word} {t : Finset (Idx w)} {K C H : ℤ} {W : ℤ → Prop} {bs : List Feed}
  {m : ℕ} {r : Record} {marked : Bool} {es : List Replay.Event}

theorem path_mode (q : Path bs m r) : m=mode bs := by cases q <;> rfl

theorem legal_offers (h : Replay.Legal marked bs m) : ∀ b ∈ bs, Offered b := by
  induction h with
  | nil => simp
  | add _ x ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|e
    · exact offered x
    exact ih b e

theorem Layout.front (h : Layout t K bs C W) (fo : ∀ b ∈ bs, Offered b) (q : Path bs m r) :
    Nonempty (Front t r C (total bs+K) W) := by
  induction h generalizing m r with
  | @first b C W p =>
    cases q with
    | add _ prev use cov =>
      cases prev
      simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
        p.run (fo b List.mem_cons_self) use cov
  | @next bs C W b d e p step ih =>
    cases q with
    | add _ prev use cov =>
      obtain ⟨old⟩ := ih (fun _ e => fo _ (List.mem_cons_of_mem _ e)) prev
      rw [path_mode prev] at use
      have result := old.run (fo b List.mem_cons_self) step use cov
      rw [show total (b::bs)+K=total bs+K+b.price by
        rw [show total (b::bs)=b.price+total bs from rfl]; omega]
      exact result

theorem Layout.paid (h : Layout t K bs C W) (legal : Replay.Legal marked bs m)
    (q : Path bs m r) :
    ∃ f : Fold w, r.value+total bs+K-loss C ≤ 2*(SquareFold.paid f t:ℤ) := by
  obtain ⟨front⟩ := h.front (legal_offers legal) q
  obtain ⟨f,a⟩ := front.finish
  exact ⟨f,by omega⟩

theorem Layout.bound (h : Layout t K bs C W) (schedule : Schedule marked es bs m H)
    (one : m=1 → K-loss C ≤ 0) :
    ∃ f : Fold w, H+K-loss C ≤ 2*max 2 (SquareFold.paid f t:ℤ)+1 := by
  obtain ⟨r,q,c⟩ := schedule.guarantee
  obtain ⟨f,p⟩ := h.paid schedule.legal q
  exact ⟨f,by omega⟩

end SquareFold.Drawing
