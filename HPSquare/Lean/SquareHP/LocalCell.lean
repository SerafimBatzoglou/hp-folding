module

public import SquareHP.Separation
public import SquareHP.Lengths

/-! Half-panels in the local lists. Distinct intervals, the two halves
    of a single interval, and different lists have disjoint face sets. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)
  {i j a b : ℕ}

noncomputable def localCell (ok : i+1 < (B.centers f l).card) (off : a ≤ 2) : B.Cell f :=
  (B.local_aligned f l).cell low ((B.numbered f low h).valid i)
    ((B.numbered f low h).valid (i+1))
    ((B.numbered f low h).mono l le_rfl (by omega) i _ (by omega) ok)
    (l := l+a) (h := l+a+2) (by omega) (by omega) le_rfl

theorem interval_disjoint (oi : i+1 < (B.centers f l).card) (oj : j+1 < (B.centers f l).card)
    (oa : a ≤ 2) (ob : b ≤ 2) (lt : i < j) :
    Disjoint (B.localCell f low h oi oa).region (B.localCell f low h oj ob).region := by
  apply Cell.side_by_side _ _ low
  intro m l₁ h₁ _ _
  simp only [localCell,Aligned.cell] at l₁ h₁ ⊢
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ j from lt) with eq|u
  · rw [eq]
  · exact ((B.numbered f low h).mono m (by omega) (by omega) (i+1) j u (by omega)).le

theorem halves_disjoint (oi : i+1 < (B.centers f l).card) (oj : j+1 < (B.centers f l).card) :
    Disjoint (B.localCell f low h oi (a := 0) (by decide)).region
      (B.localCell f low h oj (a := 2) le_rfl).region :=
  Cell.stacked _ _ low le_rfl

theorem lists_disjoint {k : ℕ} (g : Block k) (lt : l < k)
    (oi : i+1 < (B.centers f l).card) (oj : j+1 < (B.centers f k).card)
    (oa : a ≤ 2) (ob : b ≤ 2) :
    Disjoint (B.localCell f low h oi oa).region (B.localCell f low g oj ob).region := by
  apply Cell.stacked _ _ low
  change l+a+2 ≤ k+b
  unfold Block at h g
  omega

/-- A global column has a single local ordinal valid on all five rows. -/
theorem global_ordinal {x : B.Entry f} (hx : x ∈ B.good f) :
    ∃ k < (B.centers f l).card, ∀ m, l ≤ m → m ≤ l+4 →
      B.trackAt f low h k m = B.post f x m := by
  obtain ⟨k,b,e⟩ := (B.numbered f low h).onto _ (B.includes_global f hx h)
  refine ⟨k,b,fun m u v => ?_⟩
  rw [trackAt,e,B.extends_global f low h hx m u v]

theorem track_mono {m : ℕ} (u : l ≤ m) (v : m ≤ l+4) (le : i ≤ j)
    (ok : j < (B.centers f l).card) :
    B.loc (B.trackAt f low h i m) ≤ B.loc (B.trackAt f low h j m) := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · rw [eq]
  · exact ((B.numbered f low h).mono m u v i j lt ok).le

theorem bracket_interval {x y : B.Entry f} (hx : x ∈ B.good f) (hy : y ∈ B.good f)
    (left : ∀ t, t ≤ 20 → B.loc (B.post f x t) < s.guards/2)
    (right : ∀ t, t ≤ 20 → s.width t - s.guards/2 ≤ B.loc (B.post f y t))
    {r : Fin 5} (holds : (B.grid f low h r).Holds i j)
    (u : s.guards/2 ≤ j) (v : j < s.width l - s.guards/2)
    (m : ℕ) (lm : l ≤ m) (mh : m ≤ l+4) :
    B.loc (B.post f x m) ≤ B.loc (B.trackAt f low h i m) ∧
      B.loc (B.trackAt f low h (i+1) m) ≤ B.loc (B.post f y m) := by
  obtain ⟨p,hp,ep⟩ := B.global_ordinal f low h hx
  obtain ⟨q,hq,eq⟩ := B.global_ordinal f low h hy
  have t := h.range
  have a := left (l+r.val) (by omega)
  have b := right (l+r.val) (by omega)
  rw [← ep _ (by omega) (by omega)] at a
  rw [← eq _ (by omega) (by omega),h.width s _ (by omega) (by omega)] at b
  obtain ⟨ok,d,e⟩ := holds
  change B.loc (B.trackAt f low h i (l+r.val)) ≤ j at d
  change j < B.loc (B.trackAt f low h (i+1) (l+r.val)) at e
  have pi : p ≤ i := by
    by_contra! bad
    have := B.track_mono f low h (m := l+r.val) (by omega) (by omega) (i := i+1) bad hp
    omega
  have iq : i+1 ≤ q := by
    by_contra! bad
    have := B.track_mono f low h (m := l+r.val) (by omega) (by omega)
      (i := q) (j := i) (by omega) (by omega)
    omega
  rw [← ep _ lm mh,← eq _ lm mh]
  exact ⟨B.track_mono f low h lm mh pi (by omega),B.track_mono f low h lm mh iq hq⟩

end SquareHP.Rails.Size.Program
