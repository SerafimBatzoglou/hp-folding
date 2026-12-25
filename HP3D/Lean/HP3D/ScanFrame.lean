module

public import HP3D.ReverseScan

/-! Index every row in repair order. Both faces at an odd
height use the reversed ambient list. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide)

def odd (k : ℕ) := decide ((k/2)%2 ≠ 0)

def frame (k : ℕ) :=
  if odd k then (s.row k).back (s.size k) else s.row k

def ambient (a : Gaps) (k : ℕ) := if odd k then a.reverse else a

def offset (a : Gaps) (r k : ℕ) :=
  if odd k then a.length-(s.source r k+s.size k) else s.source r k

def localData (a : Gaps) (r k : ℕ) :=
  Profile.segment (ambient a k) (s.offset a r k) (s.size k)

def lookup (f : Profile.Test) (a : Gaps) (r k : ℕ) (x : ℤ) :=
  Profile.oriented (odd k) f a (s.read r k x)

theorem frame_y (k : ℕ) : (s.frame k).y = color k := by unfold frame; split <;> rfl
theorem frame_z (k : ℕ) : (s.frame k).z = level k := by unfold frame; split <;> rfl

theorem direction (k : ℕ) : (s.frame k).rev = true ↔ color k = 1 := by
  simp only [frame,odd,decide_eq_true_eq,color,row,Row.back]
  split <;> simp <;> omega

theorem at_start (k i : ℕ) :
    (s.frame k).pointAt i = pt ((s.frame k).port i+side (color k)) (color k) (level k) := by
  simp only [Row.pointAt,Row.port,Row.along,Row.line,s.frame_y,s.frame_z,side,s.direction]
  have := face k
  congr 1; split <;> omega

theorem at_end (k i : ℕ) :
    (s.frame k).pointAt (i+1) = pt ((s.frame k).port i) (color k) (level k) := by
  simp only [Row.pointAt,Row.port,Row.along,Row.line,s.frame_y,s.frame_z,s.direction,
    Nat.cast_add,Nat.cast_one]
  have := face k
  congr 1; split <;> omega

theorem next_port (k i : ℕ) :
    (s.frame k).port (i+1:ℕ) = (s.frame k).port i-side (color k) := by
  have h := congrFun ((s.at_start k (i+1)).symm.trans (s.at_end k i)) 0
  simp only [px] at h; omega

variable {a : Gaps} {r k i : ℕ} {x : ℤ}

theorem frame_spine (e : i ≤ s.size k) : (s.frame k).pointAt i ∈ s.spine k := by
  unfold frame; split
  · exact ⟨_,Nat.sub_le _ _,((s.row k).back_point e).symm⟩
  exact ⟨_,e,rfl⟩

theorem frame_has (hk : k ≤ s.last) (e : s.band x) :
    ∃ i < s.size k, (s.frame k).port i = x := by
  obtain ⟨j,l,t⟩ := s.port_has hk e
  unfold frame; split
  · refine ⟨s.size k-1-j,by omega,?_⟩
    rw [Row.back_port,show (s.size k:ℤ)-1-((s.size k-1-j : ℕ):ℤ) = j by omega,t]
  exact ⟨_,l,t⟩

theorem offset_ok (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    s.offset a r k + s.size k ≤ (ambient a k).length := by
  have := s.source_ok h hk
  unfold offset ambient; split <;> (try rw [List.length_reverse]) <;> omega

theorem local_len (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    (s.localData a r k).length = s.size k := Profile.size (s.offset_ok h hk)

theorem lookup_eq (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (e : s.band x)
    (l : i < s.size k) (g : (s.frame k).port i = x) (f : Profile.Test) :
    s.lookup f a r k x = f (ambient a k) (s.offset a r k+i) := by
  have j := s.source_ok h hk
  unfold source at j
  unfold frame at g
  unfold lookup Profile.oriented ambient offset source
  split at g
  next t =>
    have q := s.read_port (i:=s.size k-1-i) hk r e (by
      rw [Row.back_port] at g
      rw [show ((s.size k-1-i:ℕ):ℤ) = s.size k-1-(i:ℤ) by omega,g])
    rw [ite_eq_left t,ite_eq_left t,ite_eq_left t,Profile.opposite,q]
    congr 1; omega
  next t =>
    rw [ite_eq_right t,ite_eq_right t,ite_eq_right t,s.read_port hk r e g]

theorem to_chain {u : Set Cell} {n : ℕ} {B : Finset Site}
    (h : r+s.len ≤ a.length) (hk : k ≤ s.last)
    (p : Placed (s.localData a r k) u ((s.frame k).pointAt 0)
      ((s.frame k).pointAt (s.size k)) n B) :
    Placed (s.contents (Profile.segment a r s.len) k) u ((s.row k).pointAt 0)
      ((s.row k).pointAt (s.size k)) n B := by
  rw [s.slice_eq hk]
  unfold localData offset ambient frame at p
  split at p
  · rw [Profile.segment_reverse (s.source_ok h hk)] at p
    exact Row.from_back p
  exact p

end HP3D.Lower.Slide
