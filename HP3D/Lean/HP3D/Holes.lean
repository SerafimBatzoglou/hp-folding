module

public import HP3D.Alternating

/-! The actual repair starts, expressed entirely in spatial
coordinates. The middle station is X and a single successor
places the new H at the tip of X-u. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide)

def earlier (k : ℕ) (x : ℤ) := x+side (color k)
def later (k : ℕ) (x : ℤ) := x-side (color k)
def station (k : ℕ) (x : ℤ) := site (pt x (color k) (level k))
def displaced (k : ℕ) (x : ℤ) := site (tip (later k x) (color k) (level k))

def Fell (a : Gaps) (r k : ℕ) (x : ℤ) : Prop :=
  ∃ i < s.size k, (s.frame k).port i = x ∧ skipped (s.size k) (s.residual a r k) (i+1)

def blocked (a : Gaps) (r k : ℕ) (x : ℤ) :=
  s.lookup Profile.missed a r k x && !s.permit (s.lookup Profile.reserved a r) k x

def oneNext : Profile.Test := fun a i => decide (Scan.gap a (i+1) = 1)

def inner (k : ℕ) (x : ℤ) := s.band x ∧ s.band (later k x)

variable {s} {a : Gaps} {r k i : ℕ} {x : ℤ} {B : Finset Site}

theorem same_port {w : Row} {i j : ℤ} (e : w.port i = w.port j) : i = j := by
  unfold Row.port Row.line at e
  split at e <;> omega

theorem internal (hk : k ≤ s.last) (g : s.inner k x)
    (p : (s.frame k).port i = x) : i+1 < s.size k := by
  obtain ⟨j,t,e⟩ := s.frame_has hk g.2
  rw [later,← p,← s.next_port] at e
  have := same_port e
  omega

theorem fell_at (l : i < s.size k) (p : (s.frame k).port i = x) :
    s.Fell a r k x ↔ skipped (s.size k) (s.residual a r k) (i+1) = true := by
  refine ⟨?_,fun e => ⟨i,l,p,e⟩⟩
  rintro ⟨j,_,t,g⟩
  have := same_port (t.trans p.symm)
  rwa [show i = j by omega]

theorem fell_before (l : i < s.size k) (p : (s.frame k).port i = x) :
    s.Fell a r k (earlier k x) ↔ skipped (s.size k) (s.residual a r k) i = true := by
  cases i with
  | zero =>
    have u : (s.frame k).port (-1) = earlier k x := by
      rw [earlier,← p]
      simp only [Row.port,Row.line,s.direction,s.frame_y,side,Nat.cast_zero]
      have := face k
      split <;> omega
    rw [skipped]
    refine iff_of_false ?_ (by decide)
    rintro ⟨j,_,t,_⟩
    have := same_port (t.trans u.symm)
    omega
  | succ i =>
    apply fell_at (by omega : i < s.size k)
    rw [earlier,← p,s.next_port,sub_add_cancel]

theorem ask_at (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x)
    (p : (s.frame k).port i = x) :
    asking (s.size k) (s.residual a r k) i = true ↔ s.blocked a r k x = true := by
  have j := internal hk g p
  have v := s.local_len h hk
  rw [residual,asking_denied (by omega),asking,(acquired h hk).mask _ (by omega),
    allowAt,p,blocked,s.lookup_eq h hk g.1 (by omega) p]
  simp [j]

theorem recurrence (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (g : s.inner k x) :
    s.Fell a r k x ↔ s.blocked a r k x = true ∧ ¬s.Fell a r k (earlier k x) := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  rw [fell_at l p,fell_before l p,skipped,Bool.and_eq_true,ask_at h hk g p]
  simp

theorem present (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (u : s.checked a r k B)
    (g : s.band x) (f : ¬s.Fell a r k x) : station k x ∈ B := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g
  rw [fell_at l p] at f
  apply u _ l
  simp [Row.keep,s.local_len h hk,f,s.at_end,p,station]

theorem saved_at (h : r+s.len ≤ a.length) (hk : k ≤ s.last) (u : s.checked a r k B)
    (g : s.inner k x) (f : s.Fell a r k x) (d : s.lookup oneNext a r k x) :
    displaced k x ∈ B ∧ station k (later k x) ∈ B := by
  obtain ⟨i,l,p⟩ := s.frame_has hk g.1
  have j := internal hk g p
  have z := s.local_len h hk
  rw [s.lookup_eq h hk g.1 l p,oneNext,decide_eq_true_eq] at d
  have m : (s.localData a r k)[i+1]? = some 1 := by
    rw [List.getElem?_eq_getElem (by omega),(acquired h hk).get,← add_assoc,d]
  rw [fell_at l p] at f
  constructor
  · apply u _ l
    rw [Row.keep,z,ite_eq_left f,ite_eq_left m,Row.entrance,s.next_port,s.frame_y,s.frame_z,p]
    exact mem_singleton_self _
  have t : skipped (s.size k) (s.residual a r k) (i+2) = false := by
    rw [skipped,f]; simp
  apply u _ j
  rw [Row.keep,z,ite_eq_right (by rw [t]; decide),s.at_end,s.next_port,p]
  exact mem_singleton_self _

end HP3D.Lower.Slide
