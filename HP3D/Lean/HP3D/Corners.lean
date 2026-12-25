module

public import HP3D.BTest

/-! Prices at a corner, evaluated directly on physical sites. All
identities here hold on arbitrary quadruples, even before checking
that the quadruple is an FCC tetrahedron. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Check

variable {w : Word} (f : Fold w)

def tone (u : Site) : ℕ := if u ∈ f.black then 1 else 0
def mark (u v : Site) : ℕ := if v ∈ f.marks u then 1 else 0
def costly (u : Site) : ℕ := if 0 < f.loss u then 1 else 0

theorem tone_lt (u : Site) : tone f u < 2 := by unfold tone; split <;> decide
theorem mark_lt (u v : Site) : mark f u v < 2 := by unfold mark; split <;> decide
theorem costly_lt (u : Site) : costly f u < 2 := by unfold costly; split <;> decide

theorem mark_rev (u v : Site) : mark f u v = mark f v u := by
  simp only [mark,show v ∈ f.marks u ↔ u ∈ f.marks v from ⟨f.marks_symm,f.marks_symm⟩]

theorem mark_zero {u v : Site} (eq : tone f u = tone f v) : mark f u v = 0 := by
  have n : v ∉ f.marks u := by
    intro h
    apply (f.mem_opps.mp (f.marks_subset _ h)).2
    by_cases a : u ∈ f.black <;> by_cases b : v ∈ f.black <;> simp_all [tone]
  exact ite_eq_right n

theorem admissible (u v : Site) : mark f u v < options (tone f u) (tone f v) := by
  unfold options
  split
  next e => rw [mark_zero f e]; decide
  exact mark_lt f u v

/-- Number of black vertices across an edge, the same for both ends. -/
def across (u v a b : Site) := tone f (u+v-a) + tone f (u+v-b)
def outerMarks (u v a b : Site) := mark f u (u+v-a) + mark f u (u+v-b)
def mixedCode (u v a b : Site) :=
  2 * (if tone f u = 0 then across f u v a b else 2-across f u v a b) + mark f u v

theorem across_lt (u v a b : Site) : across f u v a b < 3 := by
  unfold across
  have := tone_lt f (u+v-a)
  have := tone_lt f (u+v-b)
  omega

theorem outer_lt (u v a b : Site) : outerMarks f u v a b < 3 := by
  unfold outerMarks
  have := mark_lt f u (u+v-a)
  have := mark_lt f u (u+v-b)
  omega

theorem mixed_lt (u v a b : Site) : mixedCode f u v a b < 6 := by
  unfold mixedCode
  have := across_lt f u v a b
  have := mark_lt f u v
  split <;> omega

theorem mixed_mark (u v a b : Site) : mixedCode f u v a b % 2 = mark f u v := by
  unfold mixedCode
  have := mark_lt f u v
  omega

theorem across_rev (u v a b : Site) : across f u v a b = across f v u a b := by
  simp only [across,add_comm u v]

theorem across_sym (u v a b : Site) : across f u v a b = across f u v b a := by
  exact Nat.add_comm _ _

theorem outer_sym (u v a b : Site) : outerMarks f u v a b = outerMarks f u v b a := by
  exact Nat.add_comm _ _

theorem mixed_sym (u v a b : Site) : mixedCode f u v a b = mixedCode f u v b a := by
  unfold mixedCode
  rw [across_sym f u v a b]

theorem mixed_rev {u v : Site} (hu : tone f u = 1) (hv : tone f v = 0) (a b : Site) :
    other (mixedCode f u v a b) = mixedCode f v u a b := by
  simp only [other,mixedCode,hu,hv,one_ne_zero,↓reduceIte,← across_rev f u v,← mark_rev f u v]
  have := across_lt f u v a b
  have := mark_lt f u v
  omega

def cornerC (u v a b : Site) :=
  priceC (tone f u) (tone f v) (tone f a) (tone f b)
    (mark f u v) (mark f u a) (mark f u b)
    (across f u v a b) (across f u a v b) (across f u b v a)

theorem fourC (u v a b : Site) :
    0 ≤ cornerC f u v a b + cornerC f v u a b +
      cornerC f a u v b + cornerC f b u v a := by
  unfold cornerC
  rw [mark_rev f v u,mark_rev f a u,mark_rev f a v,mark_rev f b u,mark_rev f b v,mark_rev f b a,
    across_rev f v u,across_rev f a u,across_rev f a v,across_rev f b u,
    across_rev f b v,across_rev f b a]
  exact c_nonneg (tone_lt f _) (tone_lt f _) (tone_lt f _) (tone_lt f _)
    (admissible f _ _) (admissible f _ _) (admissible f _ _) (admissible f _ _)
    (admissible f _ _) (admissible f _ _) (across_lt f _ _ _ _) (across_lt f _ _ _ _)
    (across_lt f _ _ _ _) (across_lt f _ _ _ _) (across_lt f _ _ _ _) (across_lt f _ _ _ _)

private theorem code_lt (u v : Site) : tone f v + 2*mark f u v < 4 := by
  have := tone_lt f v
  have := mark_lt f u v
  omega

theorem symC (u v a b : Site) :
    cornerC f u v a b = cornerC f u a v b ∧
    cornerC f u v a b = cornerC f u v b a := by
  have t := c_perm
  simp only [every_spec,decide_eq_true_eq] at t
  have h := t _ (tone_lt f u) _ (code_lt f u v) _ (code_lt f u a) _ (code_lt f u b)
    _ (across_lt f u v a b) _ (across_lt f u a v b) _ (across_lt f u b v a)
  unfold cornerC priceC
  rw [across_sym f u b a v,across_sym f u v b a]
  exact ⟨congrArg (fun n : ℕ => (n : ℤ) - 256) h.1,congrArg (fun n : ℕ => (n : ℤ) - 256) h.2⟩

private theorem mono_table :
    every 2 fun h => every 3 fun x => every 3 fun y => every 3 fun z =>
      decide (cRaw h h h h x y z = 256) := by decide +kernel

theorem monoC {u v a b : Site} (hv : tone f u = tone f v)
    (ha : tone f u = tone f a) (hb : tone f u = tone f b) : cornerC f u v a b = 0 := by
  have t := mono_table
  simp only [every_spec,decide_eq_true_eq] at t
  have h := t _ (tone_lt f u) _ (across_lt f u v a b) _ (across_lt f u a v b) _ (across_lt f u b v a)
  simp [cornerC,priceC,mark_zero f hv,mark_zero f ha,mark_zero f hb,← hv,← ha,← hb,h]

end HP3D.Upper
