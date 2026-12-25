module
public import TriAPX.PatchExample

/-! Two disjoint synchronization palettes. Count both visits of
every wall anchor in the nonguard H allowance. -/
@[expose] public section
namespace TriAPX.Patch
open Slots Finset
variable {k : ℕ} {S : GuardScale k}

def alphabet (front : Bool) := if front then 88 else 88+Code.palette
def markLabel (n : Bool → ℕ) (f : Bool) := Code.labels (alphabet f) (n f)
def chargeH (n : Bool → ℕ) (f : Bool) : ℤ :=
  ∑ i ∈ range (n f), (4*(markLabel n f i : ℤ)+6)

structure Anchors (S : GuardScale k) where
  W : S.Window
  n : Bool → ℕ
  x : Bool → ℕ → ℤ
  bounds : ∀ f i, i < n f →
    if f then W.m+2*S.K ≤ x f i ∧ x f i + (2*(markLabel n f i : ℤ)+4) ≤ W.b
    else W.l ≤ x f i - (2*(markLabel n f i : ℤ)+4) ∧ x f i ≤ W.m-2*S.K
  spaced : ∀ f i j, i < j → j < n f →
    200*S.E ≤ if f then x f j-x f i else x f i-x f j
  capacity : chargeH n true + chargeH n false ≤ S.B₀

namespace Anchors
variable (A : Anchors S)

abbrev Key := Σ f, Fin (A.n f)
def tag (a : A.Key) := markLabel A.n a.1 a.2
def width (f : Bool) (i : ℕ) := 2*(markLabel A.n f i : ℤ)+4
def delay (f : Bool) (i : ℕ) := ∑ j ∈ range i, A.width f j
def total (f : Bool) := A.delay f (A.n f)

theorem palette (a : A.Key) : 88 < A.tag a ∧ A.tag a ≤ 88+2*Code.palette := by
  have := Code.label_range (alphabet a.1) (A.n a.1) a.2
  unfold tag markLabel
  have : 88 ≤ alphabet a.1 ∧ alphabet a.1 ≤ 88+Code.palette := by
    unfold alphabet; split <;> omega
  omega

theorem privateSide (a b : A.Key) (h : A.tag a = A.tag b) : a.1 = b.1 := by
  have u := Code.label_range (alphabet a.1) (A.n a.1) a.2
  have v := Code.label_range (alphabet b.1) (A.n b.1) b.2
  unfold tag markLabel at h
  have e : alphabet a.1 < alphabet b.1+Code.palette ∧ alphabet b.1 < alphabet a.1+Code.palette := by omega
  unfold alphabet at e
  split_ifs at e <;> first | omega | simp_all

theorem increase (f : Bool) (i : ℕ) : A.delay f (i+1) = A.delay f i + A.width f i :=
  sum_range_succ _ _

theorem mono (f : Bool) {i j : ℕ} (h : i ≤ j) : A.delay f i ≤ A.delay f j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; unfold width; omega)

theorem nonneg (f : Bool) (i : ℕ) : 0 ≤ A.delay f i :=
  sum_nonneg (by intros; unfold width; omega)

theorem cost (f : Bool) : A.total f ≤ chargeH A.n f := by
  unfold total delay chargeH
  exact sum_le_sum (by intros; unfold width; omega)

theorem sum : A.total true + A.total false ≤ S.B₀ :=
  (add_le_add (A.cost true) (A.cost false)).trans A.capacity

theorem small (f : Bool) : 0 ≤ A.total f ∧ A.total f ≤ S.B₀ := by
  have l : 0 ≤ A.total false := A.nonneg false _
  have r : 0 ≤ A.total true := A.nonneg true _
  have := A.sum
  cases f <;> omega

theorem prefix_cost (f : Bool) (i : ℕ) (h : i < A.n f) :
    0 ≤ A.delay f i ∧ A.delay f i+A.width f i ≤ A.total f := by
  rw [←A.increase]
  exact ⟨A.nonneg _ _,A.mono f h⟩

def timing (s : ℕ) : Timing S where
  W := A.W
  insert := s
  east := A.total true
  west := A.total false
  right := (A.small true).1
  left := (A.small false).1
  reserve := by have := A.sum; have := S.reserve; omega

end Anchors
end TriAPX.Patch
