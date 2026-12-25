module

public import HP3D.BorrowRow

/-! Read a slot by its spatial abscissa, independent of the row
lengths. On the common band its gap index is a fixed base plus
exactly one independent row shift. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide) {k i : ℕ} {x : ℤ}

def band (x : ℤ) : Prop := s.t+1 ≤ x ∧ x ≤ (s.w:ℤ)-s.t-2
instance (s : Slide) (x : ℤ) : Decidable (s.band x) := by unfold band; infer_instance

def base (w k : ℕ) (x : ℤ) :=
  w*k + (if k%2 = 0 then x+color k-1 else (w:ℤ)-1-x-color k).toNat

def read (r k : ℕ) (x : ℤ) := r + base s.w k x + (s.d k).toNat

theorem base_in (h : s.band x) (k : ℕ) :
    s.w*k ≤ base s.w k x ∧ base s.w k x + s.t ≤ s.w*(k+1) := by
  have := face k
  unfold band at h
  unfold base
  rw [Nat.mul_succ]
  split <;> omega

theorem port_has (hk : k ≤ s.last) (h : s.band x) :
    ∃ i < s.size k, (s.row k).port i = x := by
  have u := s.extent k
  have e := s.extent_eq hk
  have f := face k
  unfold band at h
  simp only [row,Row.port,Row.line,Row.along,decide_eq_true_eq] at e ⊢
  by_cases g : k%2 = 0
  · simp only [g,ite_true] at e u ⊢
    exact ⟨(x+color k-1-s.enter k).toNat,by omega,by omega⟩
  simp only [g,ite_false] at e u ⊢
  exact ⟨(s.enter k-x-color k).toNat,by omega,by omega⟩

theorem read_port (hk : k ≤ s.last) (r : ℕ)
    (h : s.band x) (e : (s.row k).port i = x) :
    s.read r k x = r+s.start k+i := by
  have t := s.index hk i
  have d := s.bound k
  have f := face k
  have w := s.wide
  unfold band at h
  unfold read base
  have b : (↑(s.w*k):ℤ) = (s.w:ℤ)*k := by simp
  simp only [row,Row.port,Row.along,Row.line,atX,decide_eq_true_eq] at e t
  by_cases g : k%2 = 0
  · simp only [g,ite_true] at e t ⊢; omega
  simp only [g,ite_false] at e t ⊢; omega

def targetZ (k : ℕ) := level k - side (color k)
def target (k : ℕ) :=
  let z := (targetZ k).toNat
  if color (2*z) = color k then 2*z else 2*z+1

def active (k : ℕ) : Prop := 0 ≤ targetZ k ∧ targetZ k < s.N
instance (s : Slide) (k : ℕ) : Decidable (s.active k) := by unfold active; infer_instance

theorem target_ok (g : s.active k) :
    target k ≤ s.last ∧ level (target k) = targetZ k ∧
      color (target k) = color k ∧ target k ≠ k := by
  have u : level k ≠ targetZ k := by
    have := side_ne (face k)
    unfold targetZ; omega
  have f := face k
  have e := face (2*(targetZ k).toNat)
  have j := face_next (2*(targetZ k).toNat) (by omega)
  have c : level (target k) = targetZ k := by
    unfold active at g
    unfold level target
    dsimp only
    split <;> omega
  refine ⟨?_,c,?_,fun t => u ((congrArg level t).symm.trans c)⟩
  · unfold level at c
    unfold last
    have := g.2
    omega
  unfold target; dsimp only; split <;> omega

theorem good_level (hk : k ≤ s.last) : 0 ≤ level k ∧ level k < s.N := by
  have := s.pos; unfold last at hk; unfold level; omega

def allowed (a : Gaps) (r k : ℕ) (x : ℤ) : Bool :=
  decide (s.active k ∧ s.band x) && !Profile.reserved a (s.read r (target k) x)

theorem allow {a : Gaps} {r : ℕ} (g : s.allowed a r k x) :
    s.active k ∧ s.band x ∧ Profile.reserved a (s.read r (target k) x) = false := by
  simpa [allowed,and_assoc] using g

def source (r k : ℕ) := r+s.start k
def localMask (a : Gaps) (r k : ℕ) := Scan.word a (Scan.left a) >>> s.source r k
def data (a : Gaps) (r k : ℕ) := Profile.segment a (s.source r k) (s.size k)

variable {a : Gaps} {r : ℕ}

theorem source_ok (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    s.source r k+s.size k ≤ a.length := by
  have := s.lim hk
  unfold source size; omega

theorem slice_eq (hk : k ≤ s.last) :
    s.contents (Profile.segment a r s.len) k = s.data a r k := by
  have := s.lim hk
  unfold data source contents slice Profile.segment size
  rw [List.drop_take,List.take_take,min_eq_left (by omega),List.drop_drop]

theorem data_len (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    (s.data a r k).length = s.size k := Profile.size (s.source_ok h hk)

theorem inherit_data (h : r+s.len ≤ a.length) (hk : k ≤ s.last) :
    Inherit a (s.data a r k) (s.source r k) (s.localMask a r k) :=
  inherit_segment (s.source_ok h hk)

end HP3D.Lower.Slide
