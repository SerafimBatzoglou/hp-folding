module

public import HP3D.Turns

/-! Specialize the upper argument to k = 11. A single local price
inequality and the ridge interval count suffice. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Letter

def marked (p : Option Letter) (c : Letter) (n : Option Letter) : ℕ :=
  if c = H then if 0 < crosses c p + crosses c n then 1 else 0 else 0

def blackMarks {w : Word} (f : Fold w) :=
  ∑ x ∈ f.black, if 0 < (f.marks x).card then 1 else 0

theorem black_tally {w : Word} (f : Fold w) :
    blackMarks f = tally marked none w := by
  rw [blackMarks,Fold.black, Finset.sum_image f.unique.injOn]
  simp only [Fold.marks_card, alt_card, hs, Finset.sum_filter, tally, marked]

theorem marked_count (p) (a : Gaps) :
    tally marked p (core a) = positives a + starts (decide (p = some P)) a +
      (if p = some P then 1 else 0) := by
  induction a generalizing p with
  | nil => by_cases hp : p = some P <;> simp [core,tally_cons,marked,crosses,positives,starts,hp]
  | cons k a ih =>
    rw [gap_tally marked rfl]
    match k with
    | 0 | 1 | _+2 =>
      simp only [ih]
      by_cases hp : p = some P <;> simp [hp,positives,starts,marked,crosses] <;> omega

theorem black_core {a : Gaps} (f : Fold (core a)) :
    blackMarks f = positives a + groups a := by
  rw [black_tally, marked_count]
  rfl

def Target : Prop :=
  ∀ {w : Word} (f : Fold w), 19 * f.boundary ≤ 63 * blackMarks f + 744 * f.deficit

theorem halo (h : Target) : Halo := by
  intro a f
  have x := h f
  have y := f.deficit_boundary
  rw [black_core] at x
  rw [marks_core] at y
  have z := doubles_core a
  omega

/-- Quantities summed over black sites. -/
structure Totals where
  ridges : ℕ
  faces : ℕ
  ends : ℕ
  slots : ℕ

def Intervals (t : Totals) :=
  44*t.ridges ≤ 6*t.faces + 9*t.ends + 90*t.slots

def Prices {w : Word} (f : Fold w) (t : Totals) :=
  4*(19*f.boundary + 6*t.faces + 9*t.ends + 90*t.slots) ≤
    4*(63*blackMarks f + 44*t.ridges) + 2976*f.deficit

theorem target (h : ∀ {w : Word} (f : Fold w), ∃ t, Intervals t ∧ Prices f t) : Target := by
  intro w f
  obtain ⟨t,p,q⟩ := h f
  unfold Intervals at p
  unfold Prices at q
  omega

end HP3D.Upper
