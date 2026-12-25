module

public import CubicHP.Ladder
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

/-! Signed face coordinates and the unique dominant coordinate of an
outgoing ray. Positive tangents use the two other cyclic axes. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def Inside (r : ℤ) (x : Cell) := ∀ i, -r ≤ x i ∧ x i ≤ r

def cube (r : ℤ) : Finset Cell :=
  Finset.univ.image fun f : Axis → (Finset.Icc (-r) r : Finset ℤ) => fun a => (f a).val

@[simp] theorem mem_cube {r : ℤ} {x : Cell} : x ∈ cube r ↔ Inside r x := by
  simp only [cube,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨f,rfl⟩ i
    exact Finset.mem_Icc.mp (f i).property
  intro h
  exact ⟨fun a => ⟨x a,Finset.mem_Icc.mpr (h a)⟩,rfl⟩

theorem Inside.mono {x : Cell} {r t : ℤ} (p : Inside r x) (h : r ≤ t) : Inside t x :=
  fun i => by have := p i; omega

def rot (a : Axis) : Axis := a + 1

structure Face where
  axis : Axis
  pos : Bool
  deriving DecidableEq

namespace Face

def b (f : Face) := rot f.axis
def c (f : Face) := rot f.b

theorem ab (f : Face) : f.axis ≠ f.b := (show ∀ a : Axis, a ≠ rot a by decide) _
theorem ac (f : Face) : f.axis ≠ f.c := (show ∀ a : Axis, a ≠ rot (rot a) by decide) _
theorem bc (f : Face) : f.b ≠ f.c := (show ∀ a : Axis, a ≠ rot a by decide) _

theorem axes (f : Face) (i : Axis) : i = f.axis ∨ i = f.b ∨ i = f.c :=
  (show ∀ a i : Axis, i = a ∨ i = rot a ∨ i = rot (rot a) by decide) f.axis i

def sign (f : Face) (t : ℤ) := if f.pos then t else -t

@[simp] theorem sign_twice (f : Face) (t : ℤ) : f.sign (f.sign t) = t := by
  unfold sign
  split <;> simp

def height (f : Face) (x : Cell) := f.sign (x f.axis)

def atLevel (f : Face) (t u v : ℤ) : Cell :=
  fun i => if i = f.axis then f.sign t else if i = f.b then u else v

variable (f : Face) (t u v : ℤ)

@[simp] theorem at_a : f.atLevel t u v f.axis = f.sign t := by simp [atLevel]
@[simp] theorem at_b : f.atLevel t u v f.b = u := by simp [atLevel,f.ab.symm]
@[simp] theorem at_c : f.atLevel t u v f.c = v := by simp [atLevel,f.ac.symm,f.bc.symm]
@[simp] theorem at_h : f.height (f.atLevel t u v) = t := by simp [height]

@[simp] theorem restore (x : Cell) : f.atLevel (f.height x) (x f.b) (x f.c) = x := by
  funext i
  rcases f.axes i with rfl|rfl|rfl <;> simp [height]

theorem level_inside {r t u v : ℤ} (a : -r ≤ t ∧ t ≤ r)
    (b : -r ≤ u ∧ u ≤ r) (c : -r ≤ v ∧ v ≤ r) : Inside r (f.atLevel t u v) := by
  intro i
  rcases f.axes i with rfl|rfl|rfl
  · simp only [at_a,sign]; split <;> omega
  · simpa using b
  · simpa using c

def Dominant (f : Face) (x : Cell) :=
  0 < f.height x ∧ ∀ i, i ≠ f.axis → -f.height x < x i ∧ x i < f.height x

theorem dominant {t u v : ℤ} (bu : -t < u ∧ u < t) (bv : -t < v ∧ v < t) :
    f.Dominant (f.atLevel t u v) := by
  unfold Dominant
  rw [at_h]
  refine ⟨by omega,fun i ne => ?_⟩
  rcases f.axes i with e|rfl|rfl
  · contradiction
  · simpa using bu
  · simpa using bv

theorem Dominant.unique {f g : Face} {x : Cell} (a : f.Dominant x)
    (b : g.Dominant x) : f = g := by
  obtain ⟨p,a⟩ := a
  obtain ⟨q,b⟩ := b
  by_cases e : f.axis = g.axis
  · obtain ⟨i,s⟩ := f
    obtain ⟨j,t⟩ := g
    change i = j at e
    subst j
    cases s <;> cases t <;> simp [height,sign] at * <;> omega
  have r := a _ (Ne.symm e)
  have s := b _ e
  simp only [height,sign] at p q r s
  split at p <;> split at q <;> simp_all only [ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem outside {r : ℤ} (h : r < t) : ¬Inside r (f.atLevel t u v) := by
  intro e
  have a := e f.axis
  simp only [at_a,sign] at a
  split at a <;> omega

end Face
end CubicHP.Ratio.Grid
