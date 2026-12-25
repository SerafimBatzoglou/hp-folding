module

public import SquareFold.CapPrice
public import SquareFold.MarkedBridge

/-! Separate the insertions, fixed-center and flag obligations.
All three use the very same returned walk at each shared request. -/
@[expose] public section
namespace SquareFold.Plans
open SquareHP SquareFold.Units
variable (p : Plans)

inductive Request : {w : Word} → ℕ → Fold w → Bool → Prop where
  | mid (i : Fin 292) (group : SquareFold.Middle.finer i = false) (w : Word)
      (fit : (entry i).1 ≤ cap w)
      (short : paid (p.middle w (entry i).1) (selected w (entry i).1) < (entry i).2) :
      Request (entry i).1 (p.middle w (entry i).1)
        (SquareFold.Middle.extra i || SquareFold.Middle.directed i)
  | large (w : Word) (h : 450 ≤ lo w) : Request (cap w) (p.large w) false

def InsertionRules : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    ∀ marked, runPrice (preferred r.1 r.2) r.1 r.2 (score c f) marked

def CenterRule : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w} {e : Bool}, p.Request c f e →
    let r := arms w c
    SquareFold.Middle.v r.2.card (2*score c f+1) (units r.2) (units r.1) ≤
      4*min ((edges r.1 r.2).card:ℤ) (r.2.card:ℤ)

def FlagRule : Prop :=
  ∀ {w : Word} {c : ℕ} {f : Fold w}, p.Request c f true →
    Flag (arms w c).1 (arms w c).2 (score c f)

variable {p}

theorem Request.fit {w : Word} {c : ℕ} {f : Fold w} {e : Bool}
    (h : p.Request c f e) : 61 ≤ c ∧ c ≤ cap w := by
  cases h with
  | mid i _ _ fit _ => exact ⟨(SquareFold.Middle.entry_bounds i).1,fit⟩
  | large w lo => exact ⟨by unfold cap; omega,le_rfl⟩

theorem prices_of_tables (inserts : p.InsertionRules) (centers : p.CenterRule)
    (flags : p.FlagRule) : p.PriceBounds := by
  have at_request {w : Word} {c : ℕ} {f : Fold w} {e : Bool} (h : p.Request c f e) :
      PriceObligation c f e := by
    refine ⟨⟨cut_le _ _ _ false (inserts h false),cut_le _ _ _ true (inserts h true),
      centers h⟩,?_⟩
    rintro rfl
    exact flags h
  exact ⟨fun i g w fit short => at_request (.mid i g w fit short),
    fun w lo => at_request (.large w lo)⟩

end SquareFold.Plans
