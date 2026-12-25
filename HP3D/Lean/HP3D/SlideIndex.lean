module

public import HP3D.Offsets

/-! Connect the signed index formulas to finite list segments and
the row coordinates, including every end. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide) {k : ℕ}

def start (k : ℕ) := (s.atX k (s.enter k)).toNat
def stop (k : ℕ) := (s.atX k (s.leave k)).toNat
def size (k : ℕ) := s.stop k - s.start k

theorem forward (k : ℕ) :
    s.atX k (s.enter k) < s.atX k (s.leave k) := by
  have h := s.ordered k
  unfold atX
  split at h <;> split <;> omega

theorem nonneg (hk : k ≤ s.last) : 0 ≤ s.atX k (s.enter k) := by
  induction k with
  | zero => rw [s.first_eq]
  | succ j ih =>
    rw [s.consecutive hk]
    have := ih (by omega)
    have := s.forward j
    omega

theorem bounded {k : ℕ} (hk : k ≤ s.last) : s.atX k (s.leave k) < s.len := by
  by_cases h : k = s.last
  · subst k
    have := s.last_eq
    omega
  have g : k+1 ≤ s.last := by omega
  have := bounded g
  have := s.forward (k+1)
  have := s.consecutive g
  omega
termination_by s.last-k
decreasing_by omega

theorem start_idx (hk : k ≤ s.last) : (s.start k:ℤ) = s.atX k (s.enter k) :=
  Int.toNat_of_nonneg (s.nonneg hk)

theorem stop_idx (hk : k ≤ s.last) : (s.stop k:ℤ) = s.atX k (s.leave k) :=
  Int.toNat_of_nonneg ((s.nonneg hk).trans (s.forward k).le)

theorem lim (hk : k ≤ s.last) : s.start k < s.stop k ∧ s.stop k < s.len := by
  have := s.start_idx hk
  have := s.stop_idx hk
  have := s.forward k
  have := s.bounded hk
  omega

theorem jump (hk : k < s.last) : s.start (k+1) = s.stop k + 1 := by
  have := s.start_idx (k:=k+1) hk
  have := s.stop_idx hk.le
  have := s.consecutive hk
  omega

theorem first : s.start 0 = 0 := by rw [start,s.first_eq]; rfl

theorem final : s.stop s.last + 1 = s.len := by
  have := s.last_eq
  have := s.stop_idx (le_refl s.last)
  omega

def row (k : ℕ) : Row := ⟨s.enter k,color k,level k,decide (k%2 ≠ 0),face k⟩

def contents (a : Gaps) (k : ℕ) := slice a (s.start k) (s.stop k)

theorem count {a : Gaps} (ha : a.length = s.len) (hk : k ≤ s.last) :
    (s.contents a k).length = s.size k := by
  have := s.lim hk
  simp only [contents,slice,List.length_take,List.length_drop,size]
  omega

theorem index (hk : k ≤ s.last) (i : ℕ) :
    s.atX k ((s.row k).along i) = s.start k + (i:ℤ) := by
  rw [s.start_idx hk]
  simp only [atX,Row.along,row,decide_eq_true_eq]
  split <;> (try split) <;> omega

theorem extent_eq (hk : k ≤ s.last) :
    s.leave k = (s.row k).along (s.size k) := by
  have e : s.atX k (s.leave k) = s.atX k ((s.row k).along (s.size k)) := by
    rw [s.index hk,← s.stop_idx hk]
    have := s.lim hk
    unfold size; omega
  unfold atX at e
  split at e <;> omega

def origin (k : ℕ) := pt (s.enter k) (color k) (level k)
def dest (k : ℕ) := pt (s.leave k) (color k) (level k)

theorem init_row (k : ℕ) : (s.row k).pointAt 0 = s.origin k := by
  simp [Row.pointAt,Row.along,row,origin]

theorem end_row (hk : k ≤ s.last) : (s.row k).pointAt (s.size k) = s.dest k := by
  rw [dest,s.extent_eq hk]; rfl

theorem span_row (hk : k ≤ s.last) (x : ℤ) :
    (∃ i ≤ s.size k, (s.row k).pointAt i = pt x (color k) (level k)) ↔
    (if k%2 = 0 then s.enter k ≤ x ∧ x ≤ s.leave k
     else s.leave k ≤ x ∧ x ≤ s.enter k) := by
  rw [s.extent_eq hk]
  simp only [Row.pointAt,Row.along,row,decide_eq_true_eq]
  constructor
  · rintro ⟨i,l,e⟩
    have h := congrFun e 0
    simp only [px] at h
    split at h <;> split <;> omega
  intro u
  split at u
  · refine ⟨(x-s.enter k).toNat,by split at u <;> omega,?_⟩
    congr 1; split <;> omega
  refine ⟨(s.enter k-x).toNat,by omega,?_⟩
  congr 1; split <;> omega

theorem common (hk : k ≤ s.last) {x : ℤ}
    (lo : s.t ≤ x) (hi : x ≤ (s.w:ℤ)-s.t-1) :
    ∃ i ≤ s.size k, (s.row k).pointAt i = pt x (color k) (level k) := by
  rw [s.span_row hk]
  have e := s.extent k
  split at e <;> split <;> omega

end HP3D.Lower.Slide
