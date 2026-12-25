module

public import HP3D.SkewAnchor

/-! Use reserved gaps to extend one row on either side, with the correct orientation and the exact base set for its assigned shift. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads
variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}
variable {B P : ℕ}

variable {l : List Bool} {b x y : Gaps} {r t : ℤ}

def Run (w : ℕ) (f : Bool) (i : Fin n) (b : Gaps) (m : ℕ) (A D : Finset Site) :=
  ∃ p q, Pinned w f i (Sweep.dir n f i) p ∧ Pinned w f i (!(Sweep.dir n f i)) q ∧
    Chain b (room w (diagonal w f i)) p q m A D 0

theorem Row.launch (h : Row (F i) b r t) (g : Room n B P W w s)
    (u : Fits w s F) (v : W ≤ (F i).length) (sl : s+30 ≤ P)
    (l : P ≤ x.length+10) (m : P ≤ y.length+10) (a : Fin n → Fin s) (f : Bool) :
    Run w f i (x++Parse.orient (Sweep.dir n f i) b++y) (7+6*b.length+7)
      (base F w f a i) (pool F w f a) := by
  let X : ℤ := 10+1+(a i).val
  let A := endAt w f i false
  let D := endAt w f i true
  have a' : -3 ≤ A ∧ A ≤ -2 := by
    unfold A endAt anchor
    cases high f (Sweep.dir n f i) false <;> simp [Pads.boundary]
  have b' : 2*(w:ℤ)-1 ≤ D ∧ D ≤ 2*(w:ℤ) := by
    unfold D endAt anchor
    cases high f (Sweep.dir n f i) true <;> simp [Pads.boundary]
  have := g.close
  have := u i
  have c : A+2 ≤ X := by unfold X; omega
  have d : X+(F i).length+1 ≤ D := by unfold X; omega
  have vl : lengthX X A ≤ P-10 := by unfold lengthX X; omega
  have vr : lengthX (X+(F i).length-1) D ≤ P-10 := by unfold lengthX X; omega
  have pre := Sweep.span_le x
  have suf := Sweep.span_le y
  unfold Run
  cases e : Sweep.dir n f i
  · refine ⟨_,_,pinned _ ⟨h.ends.1,h.ends.2.1⟩,pinned _ h.ends.2.2,?_⟩
    exact h.extend _ c d (by omega) (by omega) a'.1 b'.2
  refine ⟨_,_,pinned _ h.ends.2.2,pinned _ ⟨h.ends.1,h.ends.2.1⟩,?_⟩
  have o := Sweep.span_le y.reverse
  have k := Sweep.span_le x.reverse
  rw [List.length_reverse] at o k
  simpa [Parse.orient,base,X,A,D] using (h.extend (S:=pool F w f a) (a:=y.reverse) (b:=x.reverse)
    (diagonal w f i) c d (by omega) (by omega) a'.1 b'.2).reverse

end HP3D.Profile.Runs.Skew
