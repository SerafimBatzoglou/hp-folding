module

public import SquareFold.PriorStep

/-! A history pays its running net charge, including a reserve
for the current inner cap in case this is the last match. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment
open SquareFold.Directed (lastL)
open Drawing.Opening (loss)
open Sites (Board)
open Replay (total)

def History {w : Word} (b : Board w) (x : Offer) (c : ℤ) : Prop :=
  ∃ fs K, Layout b.sites K fs (inner b.n x) (b.after (lastL x)) ∧
    Drawing.mode fs = Directed.side x ∧ prior fs = (!x.singleton) ∧
    c+loss (inner b.n x) ≤ total fs+K

variable {w : Word} {b : Board w} {g : Gains} {x y : Offer} {c : ℤ}

theorem History.first (h : Placed b g x) (o : 0 < outside b.n g x) (i : 0 < inner b.n x) :
    History b x (net g x) := by
  have t := fields g x 4 4 (openingPrice g x)
  refine ⟨_,_,opening h o i,t.1,t.2.1,?_⟩
  have := (opening_ok h.toPrice).2
  have := h.toPrice.caps
  rw [show total [firstFeed g x]=(firstFeed g x).price+0 from rfl]
  unfold net
  omega

theorem History.next (p : History b x c) (h : Placed b g x) (k : Placed b g y)
    (a : Follows b.n g x y) (q : nested b.n x y) (r : 0 < inner b.n y) :
    History b y (c+net g y) := by
  obtain ⟨fs,K,u,md,prev,wage⟩ := p
  obtain ⟨D,E,v,l⟩ := encode a k.toPrice
  have step := l.step h k q r
  have ok := l.allowed
  rw [← md] at step ok
  rw [← prev] at ok
  have z := u.next step ok
  rw [(ready q).1,(ready q).2] at z
  have t := fields g y D E v
  refine ⟨_,_,z,t.1,t.2.1,?_⟩
  rw [show total (feed g y D E v::fs)=(feed g y D E v).price+total fs from rfl,t.2.2.1]
  have := l.pay
  have := k.toPrice.caps
  have nn (i : ℤ) : 0 ≤ loss i := by unfold loss; split <;> decide
  have := nn (outside b.n g y)
  have := nn (inner b.n x)
  unfold net
  omega

theorem History.finish (p : History b x c) :
    ∃ f : Fold w, c ≤ 2*(paid f b.sites:ℤ)+1 := by
  obtain ⟨_,_,h,_,_,v⟩ := p
  obtain ⟨f,l⟩ := h.bound
  exact ⟨f,by omega⟩

theorem before (h : Follows b.n g x y) (q : nested b.n x y) (k : Placed b g y) :
    0 < inner b.n x := by
  have := h.entry.advance_bounds
  have := k.toPrice.intervals.1
  rw [q.entries]
  omega

end SquareFold.Prior
