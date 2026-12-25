module

public import SquareFold.DrawingInitial

/-! Move the origin of the padded circle two steps forward when
the first two sites on the left are taken in a double opening. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

def rebase (n s : ℤ) := if s+2 < n then s+2 else s+2-n

variable {w : Word} {t : Finset (Idx w)} {n s i : ℤ}

theorem rebase_bounds (hn : 2 < n) (l : 0 ≤ s) (u : s < n) :
    0 ≤ rebase n s ∧ rebase n s < n := by unfold rebase; split <;> omega

theorem rebase_time (fit : (w.length:ℤ) ≤ n) (hn : 2 < n) (_l : 0 ≤ s) (u : s < n)
    (p : Present t n s i) :
    Present t n (rebase n s) (if i < 2 then n+i-2 else i-2) := by
  obtain ⟨j,m,e⟩ := p
  have := j.isLt
  refine ⟨j,m,?_⟩
  unfold tick at e ⊢
  unfold rebase
  split_ifs at e ⊢ <;> omega

theorem rebase_after (fit : (w.length:ℤ) ≤ n) (hn : 2 < n) (l : 0 ≤ s) (u : s < n)
    (lo : 0 ≤ i) (p : Present t n s (2+i)) :
    Present t n (rebase n s) i := by
  have h := rebase_time fit hn l u p
  rwa [ite_eq_right (by omega),show 2+i-2=i by omega] at h

theorem Chain.two {A : ℤ} {M : ℤ → Prop} (h : Chain [2] A M) : A = 2 :=
  h.sizes.exactSmall (by decide)

def plain (b : Replay.Feed) : Replay.Record := ⟨b.a.tail,b.b.tail,3,2-b.price⟩

variable {b : Replay.Feed} {C K : ℤ} {W : ℤ → Prop} {digit : ℕ}

abbrev Base (t : Finset (Idx w)) (b : Replay.Feed) (C K : ℤ) (W : ℤ → Prop) :=
  Initial t (plain b) 0 C K W

theorem initial_short {marked : Bool} (o : b ∈ Replay.inputs marked 3) :
    (b.a.length=2 → b.a.tail=[2]) ∧ (b.b.length=2 → b.b.tail=[2]) := by
  have all : ∀ k : Bool, (Replay.inputs k 3).all (fun f =>
      decide ((f.a.length=2 → f.a.tail=[2]) ∧ (f.b.length=2 → f.b.tail=[2]))) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all marked) _ o)

end SquareFold.Drawing
