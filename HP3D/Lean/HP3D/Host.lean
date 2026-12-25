module

public import HP3D.ScanFrame

/-! A slot either belongs to the row at its height or can be
lent to the unique row requesting it. The local reservation
test may depend on the scan direction of the receiving row. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide)

abbrev Occupancy := ℕ → ℤ → Bool

def loanable (M : Occupancy) (k : ℕ) (x : ℤ) : Bool :=
  decide (s.band x) && !M k x

def permit (M : Occupancy) (k : ℕ) (x : ℤ) : Bool :=
  decide (s.active k) && s.loanable M (target k) x

def guest (M : Occupancy) (k : ℕ) : Set Cell :=
  {p | ∃ l ≤ s.last, ∃ x, p ∈ slot x (color l) (level l) ∧
    (if s.loanable M l x then s.active k ∧ target k = l else k = l)}

def house (M : Occupancy) (k : ℕ) := s.spine k ∪ s.guest M k

variable {s} {M : Occupancy} {k l : ℕ} {p : Cell}

theorem guest_same (u : p ∈ s.guest M k) (v : p ∈ s.guest M l) : k = l := by
  obtain ⟨i,_,x,g,c⟩ := u
  obtain ⟨j,_,y,h,d⟩ := v
  obtain ⟨rfl,a,b⟩ := slot_unique g h
  obtain rfl := unique a b
  split at c <;> split at d <;> try contradiction
  · have e : target k = target l := c.2.trans d.2.symm
    obtain ⟨_,r,t,_⟩ := s.target_ok c.1
    obtain ⟨_,f,u,_⟩ := s.target_ok d.1
    rw [e,u] at t
    rw [e,f] at r
    unfold targetZ at r
    rw [t] at r
    exact unique t.symm (by omega)
  exact c.trans d.symm

theorem spine_guest (u : p ∈ s.spine k) (v : p ∈ s.guest M l) : False := by
  obtain ⟨_,_,_,e,_⟩ := v
  have := slot_outside _ _ _ _ e
  have := (s.inner_info u).1
  have := face k
  omega

theorem house_apart (e : k ≠ l) (u : p ∈ s.house M k) (v : p ∈ s.house M l) : False := by
  rcases u with u|u <;> rcases v with v|v
  · exact e (unique ((s.inner_info u).1.symm.trans (s.inner_info v).1)
      ((s.inner_info u).2.symm.trans (s.inner_info v).2))
  · exact spine_guest u v
  · exact spine_guest v u
  exact e (guest_same u v)

theorem house_ok (s : Slide) (M : Occupancy) (k : ℕ) : s.house M k ⊆ s.room k := by
  rintro p (u|⟨l,b,x,g,_⟩)
  · exact .inl u
  exact .inr ⟨by rw [g.2.1]; exact s.good_level b,.inl (slot_outside _ _ _ p g)⟩

theorem local_guest (hk : k ≤ s.last) {x : ℤ}
    (v : p ∈ slot x (color k) (level k)) (f : s.band x → M k x) : p ∈ s.guest M k := by
  refine ⟨k,hk,x,v,?_⟩
  have g : s.loanable M k x = false := by
    by_cases e : s.band x
    · simp [loanable,f e]
    simp [loanable,e]
  simp [g]

theorem away_guest {x : ℤ} (v : p ∈ slot x (color k) (targetZ k)) (f : s.permit M k x) :
    p ∈ s.guest M k := by
  obtain ⟨h,w⟩ := (Bool.and_eq_true _ _).mp f
  have g : s.active k := of_decide_eq_true h
  obtain ⟨u,e,j,_⟩ := s.target_ok g
  exact ⟨target k,u,x,by rwa [j,e],by rw [ite_eq_left w]; exact ⟨g,rfl⟩⟩

end HP3D.Lower.Slide
