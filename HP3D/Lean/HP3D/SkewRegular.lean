module

public import HP3D.SkewRates

/-! Prove a uniform lower bound on the frequency of holes for every window of shifts, for both phases and both input orientations. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse
variable {L : Limit} {χ p δ : ℝ} {s m : ℕ} {a : Gaps}

def Accurate (χ p δ : ℝ) (m : ℕ) (a : Gaps) :=
  ∀ x b y, a=x++b++y → m ≤ b.length →
    |(cols b:ℝ)-b.length*χ| ≤ δ*b.length ∧
    |(gaps b:ℝ)-b.length*(χ*p)| ≤ δ*b.length

theorem Accurate.flip (h : Accurate χ p δ m a) : Accurate χ p δ m a.reverse := by
  intro x b y e z
  have d := h y.reverse b.reverse x.reverse (by simpa using congrArg List.reverse e)
    (by simpa)
  simpa only [List.length_reverse,reverse_width,reverse_gaps] using d

theorem Rates.accurate (h : Rates L χ p) (d : 0 < δ) :
    ∀ᶠ t in L.net, ∀ i n, i+n ≤ t.len →
      ∀ f, Accurate χ p δ t.span (orient f (t.partWord i n)) := by
  filter_upwards [h.width.long d,h.missing.long d] with t a b
  intro i n e f
  suffices z : Accurate χ p δ t.span (t.partWord i n) by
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
  simpa only [s] using And.intro (a _ _ q l) (b _ _ q l)

def Frequent (p δ : ℝ) (s : ℕ) (l : List Bool) :=
  ∀ x, x+s ≤ l.length → s*p ≤ countAt l x s+δ*s

theorem Rates.frequent (h : Rates L χ p) (d : 0 < δ) (e : δ ≤ 1)
    (g : Accurate χ p (δ*χ/8) m a) (l : 40000 ≤ δ*s) (u : m+9 ≤ s) (r : Bool) :
    Frequent p δ s (pattern r (sizes 1 a)) := by
  intro x y
  rw [(measure ..).1] at y
  obtain ⟨i,n,b,q,f,c,o⟩ := window a r y
  have split : a = a.take i++segment a i n++a.drop (i+n) := by
    rw [show a.take i++segment a i n=a.take (i+n) from List.take_add.symm,
      List.take_append_drop]
  have z := size b
  obtain ⟨v,t⟩ := g _ _ _ split (by omega)
  rw [z] at v t
  have m' := (abs_le.mp t).1
  have r' := Nat.cast_le (α:=ℝ) |>.mpr o
  push_cast at r'
  refine Depth.convert_bound (u:=cols (segment a i n)) (v:=n*χ) d e l (by positivity)
    h.prob.1 h.prob.2 ?_ ?_ (by convert v using 1; ring) (by linarith only [m',r'])
  · exact_mod_cast (show s ≤ cols (segment a i n)+6146 by omega)
  exact_mod_cast (show cols (segment a i n) ≤ s+6147 by omega)

end

end HP3D.Profile.Runs.Skew
