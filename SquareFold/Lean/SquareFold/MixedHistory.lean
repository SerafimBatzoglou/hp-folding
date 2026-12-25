module

public import SquareFold.MixedLetters
public import SquareFold.MixedOpen

/-! Recover the physical lengths of all pending gaps in the
center and mixed-partner drawing. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Alignment Alignment.Match
open Sites (Board)
open SquareFold.Directed (GapCode trailing Marks Strand FeedStep side lastL extraL extraR
  leadL leadR transfer_left transfer_right strand_of_gap widths room_eq extras firstFeed first_ok)
open Drawing.Opening (loss)
open Replay (Feed total)

variable {w : Word} {b : Board w} {D E c : ℤ} {x y : Offer} {f : Feed} {old : Bool}

theorem Letter.feed (l : Letter b.n x y old f D E) (h : Marks b x) (k : Marks b y)
    (q : nested b.n x y) (r : 0 < inner b.n y) :
    FeedStep (side x) f (inner b.n x) (leadL b.n x y+extraL y) (leadR b.n x y+extraR y)
      (b.after (lastL x)) := by
  refine ⟨by unfold Directed.side; split <;> decide,by rw [l.a]; simp,by rw [l.b]; simp,?_,?_,?_⟩
  · rw [l.a]
    apply strand_of_gap l.l (widths y).1 h.ends.1
    · have e := transfer_left b x y 0
      rw [add_zero] at e
      rw [e]
      simpa [Board.after] using k.firstL
    rw [transfer_left]
    exact k.endL
  · rw [l.b]
    apply strand_of_gap l.r (widths y).2
    · simpa using h.ends.2
    · have e := transfer_right q 0
      rw [add_zero,add_zero] at e
      rw [e]
      exact k.firstR
    rw [transfer_right q]
    exact k.endR
  rw [room_eq q]
  have := extras y
  unfold inner at r
  omega

def History (b : Board w) (x : Offer) (c : ℤ) : Prop :=
  ∃ fs K, Layout b.sites K fs (inner b.n x) (b.after (lastL x)) ∧
    Drawing.mode fs = side x ∧ Clear x (used fs) ∧ c ≤ total fs + K

theorem History.first (h : Marks b x) (s : Span b.n x) (r : 0 < inner b.n x)
    (v : x.charge ≤ startPrice x) : History b x (x.charge-loss (outer b.n x)) := by
  have op : Layout b.sites (-loss (outer b.n x)) [firstFeed x] (inner b.n x) (b.after (lastL x)) :=
    opening h s r
  refine ⟨_,_,op,(first_ok x).2.1,?_,?_⟩
  · unfold Clear
    cases l : x.centerLeft <;> cases j : x.singleton <;>
      simp only [used,seen,firstFeed,Directed.label,l,j] <;> decide
  rw [show total [firstFeed x] = (firstFeed x).price+0 from rfl,(first_ok x).2.2]
  omega

theorem History.next (p : History b x c) (h : Marks b x) (k : Marks b y)
    (charge : y.charge ≤ startPrice y) (entry : Entry b.n x y) (q : nested b.n x y) (r : 0 < inner b.n y) :
    History b y (c+y.charge) := by
  obtain ⟨fs,K,u,md,clear,v⟩ := p
  obtain ⟨f,D,E,l⟩ := letter entry clear
  have step := l.feed h k q r
  have a := l.allowed
  rw [← md] at step a
  have z := u.next step a
  have eq : inner b.n x-(leadL b.n x y+extraL y)-(leadR b.n x y+extraR y) = inner b.n y := by
    rw [room_eq q,inner]
    have := extras y
    omega
  have shift : (fun i => b.after (lastL x) (leadL b.n x y+extraL y+i)) = b.after (lastL y) := by
    funext i
    rw [add_assoc,transfer_left]
    simp only [lastL,Board.after,add_assoc]
  rw [eq,shift] at z
  refine ⟨_,_,z,l.mode,l.clear,?_⟩
  rw [show total (f::fs)=f.price+total fs from rfl]
  have := l.pay
  omega

theorem History.finish (p : History b x c) :
    ∃ f : Fold w, c-loss (inner b.n x) ≤ 2*(paid f b.sites:ℤ)+1 := by
  obtain ⟨_,_,h,_,_,v⟩ := p
  obtain ⟨f,l⟩ := h.bound
  exact ⟨f,by omega⟩

end SquareFold.Mixed
