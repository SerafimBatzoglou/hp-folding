module

public import SquareFold.PriorCode

/-! The incoming side and the prior partner bit determine the
restoration price. The amount of unoffered space needed through
the new tips is unaffected by restoration. -/
@[expose] public section
namespace SquareFold.Prior
open Alignment Alignment.Match
open SquareFold.Directed (leadL leadR GapCode)

variable {g : Gains} {x y : Offer} {n D E v : ℤ}

theorem encode (h : Follows n g x y) (p : Price n g y) : ∃ D E v, Code n g x y D E v := by
  by_cases u : 0 < g y
  · have gap := h.free u
    have cost := p.start
    have bound := p.bonus
    have step := h.entry
    have r : back g y = 2 := by simp [back,useX,u]
    simp only [Entry] at step
    by_cases same : x.centerLeft = y.centerLeft
    · rw [ite_eq_left same] at step
      have a := even_gap (d := entryX n x y-back g y) (by omega) (by omega)
      cases t : y.singleton with
      | false =>
        have b := even_gap (d := entryY n x y) (by simp [t] at step; omega) step.2.1
        refine ⟨_,_,_,⟨a,b,same_double same u t _ _,?_⟩⟩
        simp [full,startPrice,t] at cost bound ⊢
        split
        · have e := h.prior u
          by_cases gt : 1 < g y
          · have := (e (.inr gt)).2
            simp [this] at ‹x.singleton = true›
          omega
        omega
      | true =>
        have old := (h.prior u (.inl t)).2
        have b : GapCode 4 (entryY n x y) := by
          simp [t] at step
          unfold GapCode
          omega
        refine ⟨_,_,_,⟨a,b,same_single same u t old _,?_⟩⟩
        simp [full,startPrice,t] at cost bound ⊢
        omega
    rw [ite_eq_right same] at step
    have dbl : y.singleton = false := Bool.eq_false_iff.mpr (fun e => same (h.prior u (.inl e)).1)
    have one : ¬1 < g y := fun e => same (h.prior u (.inr e)).1
    have a := odd_gap (d := entryX n x y-back g y) (by omega) (by omega)
    have b : GapCode 3 (entryY n x y) := by unfold GapCode; omega
    refine ⟨_,_,_,⟨a,b,switched same u dbl _,?_⟩⟩
    simp [full,startPrice,dbl] at cost ⊢
    omega
  exact unshifted h.entry u

def stepL (n : ℤ) (g : Gains) (x y : Offer) := leadL n x y - backL g y
def stepR (n : ℤ) (g : Gains) (x y : Offer) := leadR n x y - backR g y

theorem Code.physical (h : Code n g x y D E v) :
    GapCode (if y.centerLeft then D else E) (stepL n g x y) ∧
    GapCode (if y.centerLeft then E else D) (stepR n g x y) := by
  have u := h.center
  have r := h.partner
  cases a : x.centerLeft <;> cases b : y.centerLeft <;>
    simp [entryX,entryY,stepL,stepR,leadL,leadR,backL,backR,Directed.extraL,Directed.extraR,a,b]
      at u r ⊢ <;> exact ⟨by assumption,by assumption⟩

theorem extent (n : ℤ) (g : Gains) (x y : Offer) :
    stepL n g x y + tailL g y = leadL n x y + Directed.extraL y ∧
    stepR n g x y + tailR g y = leadR n x y + Directed.extraR y := by
  unfold stepL stepR tailL tailR
  omega

end SquareFold.Prior
