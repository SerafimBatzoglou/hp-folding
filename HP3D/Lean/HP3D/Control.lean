module

public import HP3D.Board

/-! Spatial instructions for unmatched longs. A shifted or lifted
route must exclude a competing request on the preceding column. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode
abbrev Control := ℕ → ℤ → Mode

def choose (s : Slide) (a : Gaps) (r : ℕ) (c : Control) (k i : ℕ) :=
  if asking (s.size k) (s.unmatched a r k) i then c k ((s.frame k).port i) else stay

variable {s : Slide} {a : Gaps} {r k j i : ℕ} {c : Control} {x : ℤ}

def indexed (h : r+s.len ≤ a.length) (c : Control) (k : ℕ) (hk : k ≤ s.last) : Line where
  a := s.localData a r k
  m := s.unmatched a r k
  loan := assigned (Scan.left (ambient a k)) (s.offset a r k)
  mode := choose s a r c k
  ready := scan_ready (s.offset_ok h hk)
  alloc := (acquired h hk).alloc
  long := by
    intro i l u
    have d : Ready (s.localData a r k) (s.unmatched a r k) := scan_ready (s.offset_ok h hk)
    apply d.long i l
    unfold choose at u
    split at u
    next f => exact ((Bool.and_eq_true ..).mp f).1
    contradiction

def line (h : r+s.len ≤ a.length) (c : Control) (k : ℕ) :=
  indexed h c (min k s.last) (min_le_right ..)

theorem at_row (h : r+s.len ≤ a.length) (c : Control) (hk : k ≤ s.last) :
    line h c k = indexed h c k hk := by
  unfold line
  congr 1
  exact min_eq_left hk

theorem sized (h : r+s.len ≤ a.length) (c : Control) (hk : k ≤ s.last) :
    (line h c k).n = s.size k := by rw [at_row h c hk]; exact s.local_len h hk

theorem booked_at (h : r+s.len ≤ a.length) (c : Control) (hk : k ≤ s.last)
    (l : j < s.size k)
    (v : (line h c k).spare i) (b : (line h c k).loan i = j) :
    Scan.gap (ambient a k) (s.offset a r k+j) = 0 ∧
      Scan.used (Scan.left (ambient a k)) (s.offset a r k+j) := by
  rw [at_row h c hk] at v b
  obtain ⟨_,d,e⟩ := v
  have t := s.local_len h hk
  exact (acquired h hk).inside d e (by simpa [t]) b

theorem ask_lookup (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.band x)
    (l : i < s.size k) (p : (s.frame k).port i = x) :
    asking (s.size k) (s.unmatched a r k) i =
      (s.lookup Profile.missed a r k x && decide (i+1 < s.size k)) := by
  rw [asking,(acquired h hk).mask i (by rwa [s.local_len h hk]),s.lookup_eq h hk g l p]

theorem earlier_quiet (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.band x)
    (l : i+1 < s.size k) (p : (s.frame k).port (i+1:ℕ) = x)
    (b : s.lookup firstD a r k x) :
    asking (s.size k) (s.unmatched a r k) i = false := by
  rw [s.lookup_eq h hk g l p,firstD,Bool.and_eq_true,Bool.not_eq_true',
    ← add_assoc,Nat.add_sub_cancel] at b
  rw [asking,(acquired h hk).mask i (by rw [s.local_len h hk]; omega),b.2]; rfl

theorem clear_before (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.band x)
    (l : i < s.size k) (p : (s.frame k).port i = x)
    (b : s.lookup firstD a r k x) :
    (line h c k).used i = false := by
  rw [at_row h c hk]
  cases i
  · rfl
  case succ i =>
    rw [Line.used,Line.deniedAt,Line.miss]
    have u := earlier_quiet h hk g l p b
    rw [show (indexed h c k hk).n = s.size k from s.local_len h hk]
    change ((asking _ (s.unmatched a r k) _ && _) && _) = _
    rw [u]; rfl

def Selective (s : Slide) (a : Gaps) (r : ℕ) (c : Control) :=
  ∀ k x, c k x = over ∨ c k x = lifted → s.band x ∧ s.lookup firstD a r k x

theorem selective_side (h : r+s.len ≤ a.length) (e : Selective s a r c) (hk : k ≤ s.last) :
    (line h c k).sideClear := by
  intro i l u
  rw [sized h c hk] at l
  rw [at_row h c hk] at u ⊢
  change choose s a r c k (i+1) = over ∨ choose s a r c k (i+1) = lifted at u
  change choose s a r c k i = stay
  unfold choose at u ⊢
  split at u
  · obtain ⟨g,b⟩ := e _ _ u
    rw [earlier_quiet h hk g l rfl b]; rfl
  simp at u

end
end HP3D.Lower.Patch
