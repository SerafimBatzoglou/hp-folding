module

public import HP3D.SlideIndex

/-! End lanes are safe even if a used region contains some central
sites of other rows. It suffices for foreign sites to lie strictly
inside the common interval, or outside both faces. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset
variable (s : Slide) {k l : ℕ} {p : Cell}

def entry (k : ℕ) :=
  (if k%2 = 0 then left else right) (s.enter k) (color k) (level k)

def exit (k : ℕ) :=
  (if k%2 = 0 then right else left) (s.leave k) (color k) (level k)

def spine (k : ℕ) : Set Cell := {p | ∃ i ≤ s.size k, (s.row k).pointAt i = p}

def safe : Set Cell :=
  {p | (0 ≤ p 2 ∧ p 2 < s.N) ∧
    ((p 1 ≠ 0 ∧ p 1 ≠ 1) ∨ (s.t < p 0 ∧ p 0 < (s.w:ℤ)-s.t-1))}

def room (k : ℕ) := s.spine k ∪ s.safe

def ribbon (k : ℕ) := s.entry k ∪ s.exit k

theorem lanes (hk : k < s.last) :
    Routes (s.dest k) (s.origin (k+1)) (s.exit k ∪ s.entry (k+1)) := by
  unfold dest origin exit entry
  by_cases e : k%2 = 0
  · rw [ite_eq_left e,ite_eq_right (by omega : (k+1)%2 ≠ 0),
      show level (k+1) = level k by unfold level; omega]
    rcases s.turn_ok k e with ⟨i,j,d⟩|⟨i,j,d⟩
    · rw [i,j]
      exact (turn _ _ _ d).1
    rw [i,j,Set.union_comm]
    exact (turn _ _ _ d).2
  rw [ite_eq_right e,ite_eq_left (by omega : (k+1)%2 = 0),face_same _ e,
    show level (k+1) = level k+1 by unfold level; omega]
  exact (seam_left _ _ _ _ (s.seam_ok hk e)).1

theorem edge_info (v : p ∈ s.ribbon k) :
    p 1 = color k ∧ p 2 = level k ∧ (p 0 ≤ s.t ∨ (s.w:ℤ)-s.t-1 ≤ p 0) := by
  have e := s.extent k
  simp only [ribbon,Set.mem_union,entry,exit] at v
  split at v <;> simp only [left,right,Set.mem_ofPred_eq] at v <;> split at e <;> omega

theorem inner_info (v : p ∈ s.spine k) : p 1 = color k ∧ p 2 = level k := by
  obtain ⟨i,_,rfl⟩ := v
  exact ⟨rfl,rfl⟩

theorem safe_free (v : p ∈ s.ribbon k) : p ∉ s.safe := by
  have := s.edge_info v
  have := face k
  intro u
  simp only [safe,Set.mem_ofPred_eq] at u; omega

theorem separate (e : k ≠ l) (v : p ∈ s.ribbon k) :
    p ∉ s.ribbon l ∪ s.room l := by
  obtain ⟨c,d,_⟩ := s.edge_info v
  have f (i : p 1 = color l) (j : p 2 = level l) :=
    e (unique (c.symm.trans i) (d.symm.trans j))
  rintro (u|u|u)
  · exact f (s.edge_info u).1 (s.edge_info u).2.1
  · exact f (s.inner_info u).1 (s.inner_info u).2
  exact s.safe_free v u

theorem height_ok (hk : k ≤ s.last) (v : p ∈ s.ribbon k ∪ s.room k) :
    (s.origin 0) 2 ≤ p 2 ∧ p 2 ≤ (s.dest s.last) 2 := by
  simp only [origin,dest,pz]
  have h : level 0 = 0 := rfl
  have w := s.last_level
  have a : 0 ≤ level k ∧ level k ≤ level s.last := by unfold level; omega
  rcases v with v|v|v
  · have := (s.edge_info v).2.1; omega
  · have := (s.inner_info v).2; omega
  have := v.1; omega

theorem meet (hk : k ≤ s.last) (v : p ∈ s.room k) (h : p ∈ s.ribbon k) :
    (p ∈ s.entry k → p = s.origin k) ∧ (p ∈ s.exit k → p = s.dest k) := by
  have g := v.resolve_right (s.safe_free h)
  obtain ⟨b,c⟩ := s.inner_info g
  have u := (s.span_row hk (p 0)).mp (by rw [← b,← c,coords]; exact g)
  constructor <;> intro w <;> apply extCell _ b c <;> simp only [origin,dest,px] <;>
    simp only [entry,exit] at w <;> split at w <;> have := w.1 <;> split at u <;> omega

theorem end_apart (k : ℕ) (v : p ∈ s.entry k) : p ∉ s.exit k := by
  intro h
  have u := s.ordered k
  unfold entry at v; unfold exit at h
  split at v <;> split at h <;> have := h.1 <;> have := v.1 <;> split at u <;> omega

end HP3D.Lower.Slide
