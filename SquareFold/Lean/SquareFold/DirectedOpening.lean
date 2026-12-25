module

public import SquareFold.DirectedSites

/-! Start at the first two heads. The initial partner may already
be consumed by the opening tile, or remain on the pending list. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP Alignment Alignment.Match
open Sites (Board gap)
open Drawing (Chain Base Starts left_start right_start)
open Drawing.Opening (loss)
open Replay (Feed Gaps)

def side (m : Offer) : ℕ := if m.centerLeft then 0 else 1
def trailing (u : ℤ) : Gaps := if u = 0 then [] else [2]
def firstFeed (m : Offer) := label m.centerLeft 4 4 (!m.singleton)

variable {w : Word} {b : Board w} {m : Offer} {u i : ℤ} {M : ℤ → Prop}

theorem widths (m : Offer) : (extraL m = 0 ∨ extraL m = 2) ∧
    (extraR m = 0 ∨ extraR m = 2) := by
  unfold extraL extraR width
  split_ifs <;> simp

theorem tails (m : Offer) (d e : ℤ) :
    (label m.centerLeft d e (!m.singleton)).a.tail = trailing (extraL m) ∧
    (label m.centerLeft d e (!m.singleton)).b.tail = trailing (extraR m) := by
  cases h : m.centerLeft <;> cases k : m.singleton <;>
    simp [label,trailing,extraL,extraR,width,h,k]

theorem first_ok (m : Offer) : firstFeed m ∈ inputs 3 ∧
    (firstFeed m).mode = side m ∧ (firstFeed m).price = startPrice m := by
  cases h : m.centerLeft <;> cases k : m.singleton <;>
    simp [firstFeed,inputs,side,startPrice,h,k] <;> decide

theorem tail_chain (q : u = 0 ∨ u = 2) (a : M 0) (e : M u) :
    Chain (trailing u) u M := by
  rcases q with rfl|rfl
  · exact .nil a
  have h : Chain [2] (2+0) M :=
    .step a (by decide) ⟨by decide,rfl,fun _ => rfl⟩ (by omega)
      (.nil (by simpa using e))
  exact h

theorem tails_start {t : Finset (Idx w)} {C K : ℤ} {W : ℤ → Prop}
    (p : Base t (firstFeed m) C K W) : Starts t (firstFeed m) C K W := by
  have hs : ((firstFeed m).a.length = 2 → (firstFeed m).a.tail = [2]) ∧
      ((firstFeed m).b.length = 2 → (firstFeed m).b.tail = [2]) := by
    cases h : m.centerLeft <;> cases k : m.singleton <;> simp [firstFeed,label,h,k]
  intro digit z use
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use <;> subst z
  · subst digit
    exact ⟨p⟩
  · rename_i h
    exact left_start p (hs.1 h.1) h.2
  rename_i h
  exact right_start p (hs.2 h.1) h.2

theorem opening (h : Marks b m) (s : Shape b.n m) (r : 0 < inner b.n m) :
    Layout b.sites (-loss (outer b.n m)) [firstFeed m] (inner b.n m) (b.after (lastL m)) := by
  let y := -1-left m-span b.n m
  have e : gap (left m) y = span b.n m := by unfold gap y; omega
  have g : gap (left m+extraL m) (y+extraR m) = inner b.n m := by
    have := extras m
    unfold gap at e ⊢
    unfold inner
    omega
  have a : Chain (firstFeed m).a.tail (extraL m) (b.after (left m)) := by
    rw [firstFeed,(tails m 4 4).1]
    exact tail_chain (widths m).1 (by simpa [Board.after] using h.firstL) h.endL
  have c : Chain (firstFeed m).b.tail (extraR m) (fun i => b.right (y+i)) := by
    rw [firstFeed,(tails m 4 4).2]
    have t (i : ℤ) : b.right (y+i) = b.hit (-(right m+i)) := by
      rw [← b.opposite (left m),e,right_hit]
    apply tail_chain (widths m).2
    · rw [t 0,add_zero]
      exact h.firstR
    rw [t]
    exact h.endR
  have q := Sites.initial (f := firstFeed m) (k := 0) a c (g.symm ▸ r)
    (by rw [e]; exact s.span_bounds.2) (by rw [e]; exact span_odd s) (Or.inl rfl)
  rw [g,e] at q
  simp only [Nat.cast_zero,mul_zero,zero_sub] at q
  exact .first (tails_start q) (first_ok m).1

end SquareFold.Directed
