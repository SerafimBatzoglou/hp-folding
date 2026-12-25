module
public import TriAPX.UnitRoots

/-! Instantiate the manuscript's local drawing constants and tags.
Each radius uses a common reference spelling for all its displacements. -/
@[expose] public section
namespace TriAPX.DiskLabels
open Slots Finset
variable (D : DiskLabels)

def K := 100*spanBudget 1 D.spacing
def error := 1000*D.K
def width := 110*D.spacing

theorem scales : 0 < D.width ∧ D.width+2 ≤ D.K ∧ 8*D.K ≤ D.error := by
  unfold error K width spanBudget spacing
  push_cast
  omega

def unit (h : Fin D.levels) (i : ℕ) (R a : ℤ) (l : 0 ≤ a) (r : a+D.width ≤ R) :
    Outer 1 D.spacing where
  rack := D.rack h i
  live := by decide
  S := ⟨R,D.K,D.width,a,by have := D.scales; omega,l,D.scales.1,r⟩
  width := by simp [width,axis]; ring
  scale := rfl

def refUnit (h : Fin D.levels) (i : ℕ) {R : ℤ} (large : 10^18*D.error ≤ R) :=
  D.unit h i R 0 le_rfl (by have := D.scales; omega)

theorem label_at (h : Fin D.levels) (i : ℕ) {R : ℤ} (large : 10^18*D.error ≤ R)
    (a : PairId 1) : (D.refUnit h i large).slideText.tag a = D.label h i a.1 :=
  D.tag h i a.1

theorem unit_rack (h : Fin D.levels) (i : ℕ) {R a : ℤ}
    (l : 0 ≤ a) (r : a+D.width ≤ R) : (D.unit h i R a l r).rack = D.rack h i := rfl

theorem unit_radius (h : Fin D.levels) (i : ℕ) {R a : ℤ}
    (l : 0 ≤ a) (r : a+D.width ≤ R) : (D.unit h i R a l r).S.R = R := rfl

theorem ref_rack (h : Fin D.levels) (i : ℕ) {R : ℤ} (large : 10^18*D.error ≤ R) :
    (D.refUnit h i large).rack = D.rack h i := rfl

theorem ref_radius (h : Fin D.levels) (i : ℕ) {R : ℤ} (large : 10^18*D.error ≤ R) :
    (D.refUnit h i large).S.R = R := rfl


theorem same (h : Fin D.levels) (i : ℕ) {R a : ℤ} (large : 10^18*D.error ≤ R)
    (l : 0 ≤ a) (r : a+D.width ≤ R) :
    (D.refUnit h i large).slideText = (D.unit h i R a l r).slideText :=
  (D.refUnit h i large).slide_same (D.unit h i R a l r)
    ((D.ref_rack h i large).trans (D.unit_rack h i l r).symm)
    ((D.ref_radius h i large).trans (D.unit_radius h i l r).symm)

def displaced (h : Fin D.levels) (i : ℕ) {R a : ℤ} (large : 10^18*D.error ≤ R)
    (l : 0 ≤ a) (r : a+D.width ≤ R) :
    (D.refUnit h i large).slideText.Traces (D.unit h i R a l r).slide univ :=
  (D.refUnit h i large).displaced (D.unit h i R a l r)
    ((D.ref_rack h i large).trans (D.unit_rack h i l r).symm)
    ((D.ref_radius h i large).trans (D.unit_radius h i l r).symm)

end TriAPX.DiskLabels
