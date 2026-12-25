module

public import HP3D.DepthMean

/-! The rates of all column counts apply on every long subword of an interval, including after reversal. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts Parse
variable {L : Limit} {j : ℕ} {χ : ℝ} {p : ℕ → ℝ}

theorem reverse_width (j : ℕ) (a : Gaps) : (stream j a.reverse).length=(stream j a).length := by
  simp [stream_eq,Parse.reverse,List.length_flatMap,List.map_reverse]

theorem reverse_layer (j i : ℕ) (a : Gaps) :
    layer (stream j a.reverse) i = layer (stream j a) i := by
  have g (l : List ℕ) : layer (l.reverse.flatMap (emit j)) i=layer (l.flatMap (emit j)) i := by
    induction l with
    | nil => rfl
    | cons m l ih => simp [layer,add_comm] at ih ⊢; omega
  rw [stream_eq,stream_eq,Parse.reverse,g]

theorem income_rev (j : ℕ) (e : j < 12) (a : Gaps) :
    income (Bid.variableDepth j).money a.reverse = income (Bid.variableDepth j).money a := by
  rw [income_eq _ e,income_eq _ e,Parse.reverse,List.map_reverse,List.sum_reverse]

theorem expected_rev (j : ℕ) (a : Gaps) : expected j a.reverse=expected j a := by
  unfold expected
  rw [reverse_width,show densityCount (stream j a.reverse)=densityCount (stream j a)
    from funext fun i => congrArg Nat.cast (reverse_layer j i a)]

def Accurate (j : ℕ) (χ : ℝ) (p : ℕ → ℝ) (δ : ℝ) (m : ℕ) (a : Gaps) :=
  ∀ x b y, a=x++b++y → m ≤ b.length →
    |((stream j b).length:ℝ)-b.length*χ| ≤ δ*b.length ∧
    ∀ i ≤ (key j).k, |(layer (stream j b) i:ℝ)-b.length*(χ*p i)| ≤ δ*b.length

theorem Accurate.flip {a : Gaps} {m : ℕ} {δ : ℝ} (h : Accurate j χ p δ m a) :
    Accurate j χ p δ m a.reverse := by
  intro x b y e z
  have d := h y.reverse b.reverse x.reverse (by simpa using congrArg List.reverse e)
    (by simpa)
  simp only [List.length_reverse,reverse_width,reverse_layer] at d
  exact d

theorem Rates.accurate (h : Rates L j χ p) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t in L.net, ∀ i n, i+n ≤ t.len →
      ∀ f, Accurate j χ p δ t.span (orient f (t.partWord i n)) := by
  filter_upwards [h.width.long d,eventually_all.mpr
    (fun r : Fin ((key j).k+1) => (h.level r.val).long d)] with t a b
  intro i n e f
  suffices z : Accurate j χ p δ t.span (t.partWord i n) by
    cases f
    · exact z
    exact z.flip
  intro x w y g l
  have u := t.size_part e
  rw [g,List.length_append,List.length_append] at u
  have s : t.partWord (i+x.length) w.length=w := by
    rw [← Columns.segment_part (l:=n) t (by omega),g]
    simp [segment]
  have q : i+x.length+w.length ≤ t.len := by omega
  refine ⟨by simpa only [s] using a _ _ q l,?_⟩
  intro r hr
  simpa only [s] using b ⟨r,by omega⟩ _ _ q l

end

end HP3D.Profile.Runs.Depth
