module

public import HP3D.LanePair

/-! The three families of ladders in DRIFT and BORROW. A lane is
labeled by the fixed coordinates, without its starting height. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid

def right (x y z : ℤ) : Set Cell := {p | x ≤ p 0 ∧ p 1 = y ∧ p 2 = z}
def left (x y z : ℤ) : Set Cell := {p | p 0 ≤ x ∧ p 1 = y ∧ p 2 = z}

theorem turn (x u z : ℤ) (e : u = x ∨ u = x-1) :
    Both (pt x 0 z) (pt u 1 z) (right x 0 z ∪ right u 1 z) := by
  let d := pt 1 0 0
  have h : Step (pt x 0 z) (pt u 1 z) := by
    rcases e with rfl|rfl <;> simp only [step_delta,px,py,pz,sub_self,sub_right_comm] <;> decide
  have a : Step (pt x 0 z+d) (pt u 1 z) ∨ Step (pt x 0 z) (pt u 1 z+d) := by
    rcases e with rfl|rfl
    · left
      simp [step_delta,d]
      decide
    right
    simp [step_delta,d]
    decide
  apply (parallel h (d:=d) (by exact (show Adj (site 0) (site (pt 1 0 0)) by decide)) a
    1 (by simp) rfl).mono
  rintro p (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)
  · exact .inl ⟨le_rfl,rfl,rfl⟩
  · exact .inr ⟨le_rfl,rfl,rfl⟩
  · left; simp [right,ray,d]; omega
  right; simp [right,ray,d]; omega

theorem seam_left (x u y z : ℤ) (e : u = x ∨ u = x-1) :
    Both (pt x y z) (pt u y (z+1)) (left x y z ∪ left u y (z+1)) := by
  let d := pt (-1) 0 0
  have h : Step (pt x y z) (pt u y (z+1)) := by
    rcases e with rfl|rfl <;> simp [step_delta] <;> decide
  have a : Step (pt x y z+d) (pt u y (z+1)) ∨ Step (pt x y z) (pt u y (z+1)+d) := by
    rcases e with rfl|rfl
    · right
      simp [step_delta,d]
      decide
    left
    simp [step_delta,d,sub_eq_add_neg]
    decide
  apply (parallel h (d:=d) (by exact (show Adj (site 0) (site (pt (-1) 0 0)) by decide)) a
    2 (by simp) rfl).mono
  rintro p (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)
  · exact .inl ⟨le_rfl,rfl,rfl⟩
  · exact .inr ⟨le_rfl,rfl,rfl⟩
  · left; simp [left,ray,d]
  right; simp [left,ray,d]

def slot (x y z : ℤ) : Set Cell :=
  {p | p 0 = x ∧ p 2 = z ∧ (y = 0 ∧ p 1 < 0 ∨ y = 1 ∧ 1 < p 1)}

def tip (x y z : ℤ) := pt x (3*y-1) z
def out (y : ℤ) := pt 0 (2*y-1) 0

theorem in_slot (x y z : ℤ) (hy : y = 0 ∨ y = 1) (i : ℕ) :
    ray (tip x y z) (out y) i ∈ slot x y z := by
  rcases hy with rfl|rfl <;> simp [slot,tip,ray,out] <;> omega

theorem slot_free (x y z a b c : ℤ) (hb : b = 0 ∨ b = 1) :
    pt a b c ∉ slot x y z := by
  simp [slot]
  omega

theorem slot_unique {x y z a b c : ℤ} {p : Cell} (h : p ∈ slot x y z)
    (g : p ∈ slot a b c) : x = a ∧ y = b ∧ z = c := by
  simp only [slot,Set.mem_ofPred_eq] at *
  omega

theorem slot_pair (u y z : ℤ) (hy : y = 0 ∨ y = 1) :
    Ports (tip u y z) (tip (u+1) y z) (out y) := by
  refine ⟨?_,?_,?_,ray_apart 0 (by simp [tip]) rfl⟩
  · rcases hy with rfl|rfl <;> unfold Step Adj <;> decide
  · simp [step_delta,tip]
    decide
  rcases hy with rfl|rfl
  · right
    simp [step_delta,tip,out]
    decide
  left
  simp [step_delta,tip,out]
  decide

def strip (x y z : ℤ) : Set Cell := {pt x y z,pt (x+1) y z}

theorem loan (x u y z : ℤ) (hy : y = 0 ∨ y = 1)
    (e : u = x-y ∨ u = x+1-y) :
    Both (pt x y z) (pt (x+1) y z)
      (strip x y z ∪ (slot u y z ∪ slot (u+1) y z)) := by
  have i : Step (pt x y z) (tip u y z) := by
    rcases hy with rfl|rfl <;> rcases e with rfl|rfl <;>
      simp [step_delta,tip] <;> decide
  have j : Step (tip (u+1) y z) (pt (x+1) y z) := by
    apply Grid.Step.symm
    rcases hy with rfl|rfl <;> rcases e with rfl|rfl <;>
      simp [step_delta,tip] <;> decide
  have h : Step (pt x y z) (pt (x+1) y z) := by simp [step_delta]; decide
  have common : Step (tip u y z) (pt (x+1) y z) ∨ Step (pt x y z) (tip (u+1) y z) := by
    rcases e with rfl|rfl
    · right; rcases hy with rfl|rfl <;> simp [step_delta,tip] <;> decide
    left; apply Grid.Step.symm
    rcases hy with rfl|rfl <;> simp [step_delta,tip] <;> decide
  have l : lanes (tip u y z) (tip (u+1) y z) (out y) ⊆ slot u y z ∪ slot (u+1) y z := by
    rintro _ (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact .inl (in_slot _ _ _ hy k)
    exact .inr (in_slot _ _ _ hy k)
  have n (w : ℤ) : pt w y z ∉ lanes (tip u y z) (tip (u+1) y z) (out y) :=
    fun q => (l q).elim (slot_free _ _ _ _ _ _ hy) (slot_free _ _ _ _ _ _ hy)
  apply ((slot_pair u y z hy).both i j h common (n _) (n _)).mono
  rintro p (rfl|rfl|q)
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  exact .inr (l q)

theorem hh {p q : Cell} (h : Step p q) : Placed [0] {p,q} p q 5 {site p,site q} :=
  endpoints _ ((Wire.edge h (step_ne h)).mono (Set.Subset.refl _) (by decide))

theorem single (x y z : ℤ) (hy : y = 0 ∨ y = 1) :
    let p := pt x y z
    let q := pt (x+1) y z
    let region := strip x y z ∪ slot (x+1-y) y z
    Placed [1] region p q 5 {site p,site q} ∧ Placed [1] region q p 5 {site q,site p} := by
  let p := pt x y z
  let q := pt (x+1) y z
  let t := tip (x+1-y) y z
  have a : Step p t := by
    rcases hy with rfl|rfl <;> simp [p,t,step_delta,tip] <;> decide
  have b : Step q t := by
    rcases hy with rfl|rfl <;> simp [q,t,step_delta,tip] <;> decide
  have n : p ≠ q := by
    intro h
    simpa [p,q] using congrFun h 0
  have e : t ∈ slot (x+1-y) y z := by simpa [t] using in_slot (x+1-y) y z hy 0
  have sub : insert p (insert q {t}) ⊆ strip x y z ∪ slot (x+1-y) y z := by
    rintro _ (rfl|rfl|h)
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    exact .inr ((Set.mem_singleton_iff.mp h).symm ▸ e)
  refine ⟨endpoints _ ((via a b.symm n).mono sub (by decide)),?_⟩
  rw [Set.insert_comm] at sub
  exact endpoints _ ((via b a.symm n.symm).mono sub (by decide))

end HP3D.Lower
