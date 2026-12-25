module

public import SquareFold.Products

/-! Select the names of the arms by their actual numbers of units.
Use one set of drawing bounds for the first three groups of arithmetic
requests and for the infinite range. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Units

def arms (w : Word) (c : ℕ) :=
  let l := leftSites w c
  let r := rightSites w c
  if units r ≤ units l then (l,r) else (r,l)

def score {w : Word} (c : ℕ) (f : Fold w) := max 2 (paid f (selected w c) : ℤ)

def Obligation {w : Word} (c : ℕ) (f : Fold w) (extra : Bool) : Prop :=
  let r := arms w c
  Nonempty (Products r.1 r.2 (score c f)) ∧
    (extra = true → Flag r.1 r.2 (score c f))

variable {w : Word} {c : ℕ}

theorem chosen (fit : c ≤ cap w) :
    let r := arms w c
    units r.2 ≤ units r.1 ∧ (c-1)/2 ≤ r.1.card ∧ (c-1)/2 ≤ r.2.card ∧
    Middle.Populations w c r.1.card r.2.card := by
  obtain ⟨l,h⟩ := sizes fit
  have sub : (c-1)/2 ≤ c/2 := Nat.div_le_div_right (Nat.sub_le _ _)
  simp only [arms,Middle.Populations]
  split
  · exact ⟨‹_›,l.ge,sub.trans h.ge,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨(lt_of_not_ge ‹_›).le,sub.trans h.ge,l.ge,Or.inr ⟨rfl,rfl⟩⟩

theorem at_entry {i : Fin 292} (fit : (entry i).1 ≤ cap w)
    (f : Fold w) (group : Middle.finer i = false)
    (h : Obligation (entry i).1 f (Middle.extra i || Middle.directed i)) :
    (entry i).2 ≤ paid f (selected w (entry i).1) := by
  obtain ⟨⟨p⟩,flag⟩ := h
  obtain ⟨ord,ms,mt,pop⟩ := chosen fit
  have ledger := p.ledger ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)
  by_cases e : Middle.easy i = true
  · exact Middle.earned fit pop e f ledger
  have a : Middle.extra i = true ∨ Middle.directed i = true := by
    by_contra! bad
    simp [Middle.finer,Middle.detailed,e,bad.1,bad.2] at group
  have extended := p.directed ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)
    (flag (Bool.or_eq_true_iff.mpr a))
  rcases a with a|a
  · exact Middle.earned_flags fit pop a f extended.toFlagLedger
  have pass := Middle.chosen fit pop (Middle.directedCoverage a)
  have bound := Middle.directed_score pass extended
  have := (Middle.entry_bounds i).2
  unfold score at bound
  omega

theorem at_cap (w : Word) (f : Fold w) (h : Obligation (cap w) f false) :
    ∃ N L : ℤ, Large.Populations w N L ∧
      Nonempty (Large.Ledger (lo w) N L (score (cap w) f)) := by
  obtain ⟨⟨p⟩,_⟩ := h
  obtain ⟨ord,ms,mt,pop⟩ := chosen (w := w) (c := cap w) le_rfl
  have e : (cap w-1)/2 = lo w := by unfold cap; split <;> omega
  rw [e] at ms mt
  exact ⟨_,_,pop,⟨p.ledger ord (Int.ofNat_le.mpr ms) (Int.ofNat_le.mpr mt)⟩⟩

end Units

namespace Plans
variable {p : Plans}

def Common (p : Plans) : Prop :=
  (∀ i : Fin 292, SquareFold.Middle.finer i = false →
    ∀ w, (entry i).1 ≤ cap w →
      let c := (entry i).1
      paid (p.middle w c) (selected w c) < (entry i).2 →
        Units.Obligation c (p.middle w c)
          (SquareFold.Middle.extra i || SquareFold.Middle.directed i)) ∧
  (∀ w, 450 ≤ lo w → Units.Obligation (cap w) (p.large w) false)

theorem middle_of_common (common : p.Common) (finer : p.Finer) : p.Middle := by
  intro i w fit special
  cases g : SquareFold.Middle.finer i with
  | true => exact finer i g w fit special
  | false =>
    by_contra! short
    exact short.not_ge (Units.at_entry fit _ g (common.1 i g w fit short))

theorem drawings_of_common (common : p.Common) : p.Drawings :=
  fun w h => Units.at_cap w _ (common.2 w h)

end Plans
end SquareFold
