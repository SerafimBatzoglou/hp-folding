module

public import SquareFold.WeightPrice

/-! Project live Y bins to actual preceding X sites, retaining only
the final X of each spacing-two cluster. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Cuts
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}
    {x y z u : ℤ} {s t : Finset ℤ}

def between (x y z : ℤ) :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

theorem next_order (m : x ∈ s) (p : z ∈ s) (o : predecessor s y = x)
    (d : y ∉ s) (n : x ≠ z) : between x y z := by
  have := gap_order m p o (fun e => d (e ▸ p)) (fun e => d (e ▸ m))
  unfold between
  omega

theorem last_coord (m : x ∈ s) (o : predecessor s y = x)
    (d : y ∉ s) (f : y ≠ x+1) : x+2 ∉ s := by
  intro p
  have := next_order m p o d (by omega)
  unfold between at this
  omega

theorem sub_owner (h : EvenSpace s) (m : x ∈ s)
    (o : predecessor s y = x) (d : y ∉ s)
    (a : t ⊆ s) (ne : t.Nonempty) :
    predecessor t y = predecessor t (x+1) := by
  let u := predecessor t y
  let v := predecessor t (x+1)
  have i : u ∈ t := predecessor_mem ne y
  have j : v ∈ t := predecessor_mem ne (x+1)
  have n : x+1 ∉ s := fun p => by have := h _ m _ p; omega
  change u = v
  by_contra bad
  have b := next_order i j rfl (fun p => d (a p)) bad
  have c := next_order j i rfl (fun p => n (a p)) (Ne.symm bad)
  have e : x = v ∨ between x y v := or_iff_not_imp_left.mpr (next_order m (a j) o d)
  have f : x = u ∨ between x y u := or_iff_not_imp_left.mpr (next_order m (a i) o d)
  unfold between at *
  omega

theorem sep_coord (d : Disjoint A B) (m : x ∈ X rev (isolated A B)) (a : y ∈ X rev B) :
    x ≠ y ∧ x+1 ≠ y ∧ y+1 ≠ x := by
  obtain ⟨i,p,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨j,q,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨r,no⟩ := Finset.mem_filter.mp p
  have h : ¬ Along i j := fun e => no ⟨j,q,e⟩
  refine ⟨fun e => Finset.disjoint_left.mp d r ((coord_inj rev e).symm ▸ q),?_⟩
  unfold Along at h
  cases rev <;> simp [coord] <;> omega

def follow (t : Finset ℤ) (x : ℤ) := -1-predecessor (heads (reflect (-1) t)) (-1-x)

theorem follow_between (n : x ∉ t) (p : z ∉ t)
    (no : ∀ h ∈ t, h+1 ≠ x ∧ h+1 ≠ z) (m : y ∈ t) (b : between x y z) :
    between x (follow t x) z := by
  let R := heads (reflect (-1) t)
  have k : -1-y ∈ reflect (-1) t := reflected.mpr (by rwa [show -1-(-1-y)=y by omega])
  let v := rep (reflect (-1) t) (-1-y)
  have j : v ∈ R := rep_mem k
  have hv : -1-v ∈ t := reflected.mp (head_mem j)
  have r : between x (-1-v) z := by
    have := no y m
    have f : -1-v ≠ x := fun e => n (e ▸ hv)
    have g : -1-v ≠ z := fun e => p (e ▸ hv)
    have e : -1-y = v ∨ -1-y = v+2 := by
      rcases (rep_eq j (z := -1-y)).mp rfl with a|a
      · exact Or.inl a
      exact Or.inr a.2
    unfold between at *
    omega
  let u := predecessor R (-1-x)
  have i : u ∈ R := predecessor_mem ⟨v,j⟩ _
  have d : -1-x ∉ R := fun e => n (by simpa using reflected.mp (head_mem e))
  change between x (-1-u) z
  by_cases e : u = v
  · rwa [e]
  have a := next_order i j rfl d e
  unfold between at *
  omega

end SquareFold.Units.Arc
