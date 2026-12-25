module

public import SquareFold.PriorSite

/-! Use the extended opening charges for the two original
partners, with the actual heads shifted on a restored X arm. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP (Word Idx)
open Alignment Alignment.Match
open Sites (Board gap)
open SquareFold.Directed (trailing tail_chain side lastL)
open Drawing (Chain Base Starts left_start right_start)
open Drawing.Opening (loss)

def feed (g : Gains) (m : Offer) (D E v : ℤ) :=
  label m.centerLeft D E (useX g m) (!m.singleton) v

def openingPrice (g : Gains) (m : Offer) : ℤ :=
  if useX g m then (if m.singleton then 4 else 6) else startPrice m

def firstFeed (g : Gains) (m : Offer) := feed g m 4 4 (openingPrice g m)

variable {w : Word} {b : Board w} {m : Offer} {g : Gains} {n : ℤ}

theorem fields (g : Gains) (m : Offer) (D E v : ℤ) :
    let f := feed g m D E v
    f.mode = side m ∧ isPair f = (!m.singleton) ∧ f.price = v ∧
    f.a = (if m.centerLeft then D else E) :: trailing (tailL g m) ∧
    f.b = (if m.centerLeft then E else D) :: trailing (tailR g m) := by
  cases a : m.centerLeft <;> cases h : m.singleton <;> cases u : useX g m <;>
    simp [feed,label,side,isPair,arm,a,h,u,tailL,tailR,backL,backR,back,
      Directed.extraL,Directed.extraR,width,trailing]

theorem opening_ok (h : Price n g m) :
    firstFeed g m ∈ inputs 3 false ∧ full g m ≤ (firstFeed g m).price := by
  constructor
  · cases a : m.centerLeft <;> cases k : m.singleton <;> cases u : useX g m <;>
      simp [firstFeed,feed,openingPrice,startPrice,inputs,start,a,k,u]
  rw [firstFeed,(fields _ _ _ _ _).2.2.1]
  have e := h.start
  have a := h.bonus
  unfold full openingPrice useX
  unfold startPrice at *
  simp only [decide_eq_true_eq]
  split_ifs at * <;> omega

theorem tails_start {t : Finset (Idx w)} {C K : ℤ} {W : ℤ → Prop}
    (p : Base t (firstFeed g m) C K W) : Starts t (firstFeed g m) C K W := by
  have hs : ((firstFeed g m).a.length = 2 → (firstFeed g m).a.tail = [2]) ∧
      ((firstFeed g m).b.length = 2 → (firstFeed g m).b.tail = [2]) := by
    cases e : m.centerLeft <;> cases k : m.singleton <;> cases u : useX g m <;>
      simp [firstFeed,feed,label,arm,e,k,u]
  intro digit z use
  simp only [Replay.seed,↓reduceIte] at use
  split_ifs at use <;> simp only [Option.some.injEq] at use <;> subst z
  · subst digit
    exact ⟨p⟩
  · rename_i h
    exact left_start p (hs.1 h.1) h.2
  rename_i h
  exact right_start p (hs.2 h.1) h.2

theorem opening (h : Placed b g m) (o : 0 < outside b.n g m) (i : 0 < inner b.n m) :
    Layout b.sites (-loss (outside b.n g m)) [firstFeed g m] (inner b.n m)
      (b.after (lastL m)) := by
  let y := -1-firstL g m-(span b.n m+back g m)
  have e : gap (firstL g m) y = span b.n m + back g m := by unfold gap y; omega
  have t := fields g m 4 4 (openingPrice g m)
  have a : Chain (firstFeed g m).a.tail (tailL g m) (b.after (firstL g m)) := by
    rw [firstFeed,t.2.2.2.1,List.tail_cons]
    apply tail_chain (widths g m).1
    · simpa [Board.after] using h.starts.1
    rw [Board.after,(endpoints g m).1]
    exact h.marks.endL
  have c : Chain (firstFeed g m).b.tail (tailR g m) (fun j => b.right (y+j)) := by
    rw [firstFeed,t.2.2.2.2,List.tail_cons]
    have r (j : ℤ) : b.right (y+j) = b.hit (-(firstR g m+j)) := by
      rw [← b.opposite (firstL g m),e,right_site]
    apply tail_chain (widths g m).2
    · rw [r 0,add_zero]
      exact h.starts.2
    rw [r,(endpoints g m).2]
    exact h.marks.endR
  have rem : gap (firstL g m+tailL g m) (y+tailR g m) = inner b.n m := by
    have := (sides g m).2
    unfold gap at e ⊢
    unfold inner
    omega
  have far : b.n - gap (firstL g m) y = outside b.n g m := by
    unfold outside outer
    omega
  have odd : gap (firstL g m) y % 2 = 1 := by
    have := h.odd
    have := b.even
    rw [e,span_eq]
    unfold back width
    split_ifs <;> omega
  have q := Sites.initial (f := firstFeed g m) (k := 0) a c (rem.symm ▸ i)
    (by omega) odd (Or.inl rfl)
  rw [rem,far,(endpoints g m).1] at q
  simp only [Nat.cast_zero,mul_zero,zero_sub] at q
  exact .first (tails_start q) (opening_ok h.toPrice).1

end SquareFold.Prior
