module

public import FccHP.Marks

/-! Double counting oriented incidences across the H boundary. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} (f : Fold w)

/-- An arbitrary weight on the two orientations of each mixed edge is
counted once at each end, even if one end is an unoccupied site. -/
theorem sum_mixed (N : Site → Finset Site) (sub : ∀ x, N x ⊆ f.opps x)
    (sym : ∀ {x y}, y ∈ N x → x ∈ N y) (g : Site → Site → ℕ) :
    ∑ x ∈ f.support, ∑ y ∈ N x, g x y =
    ∑ x ∈ f.black, ∑ y ∈ N x, (g x y + g y x) := by
  let W (x y : Site) := if y ∈ N x then g x y else 0
  have s (x : Site) (h : Site → ℕ) :
      ∑ y ∈ N x, h y = ∑ y ∈ f.support, if y ∈ N x then h y else 0 := by
    rw [← Finset.sum_filter]
    have eq : f.support.filter (· ∈ N x) = N x := by
      ext y
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun a => f.opps_subset x (sub x a)
    rw [eq]
  have t (x y : Site) :
      W x y = (if x ∈ f.black then W x y else 0) + (if y ∈ f.black then W x y else 0) := by
    by_cases h : y ∈ N x
    · have op := (f.mem_opps.mp (sub x h)).2
      unfold Opp at op
      split_ifs <;> simp_all only [iff_true, iff_false, not_true_eq_false, Nat.zero_add, Nat.add_zero]
    · simp [W,h]
  have allW (x : Site) : ∑ y ∈ N x, g x y = ∑ y ∈ f.support, W x y := s x (g x)
  simp_rw [allW]
  conv_lhs => arg 2; ext x; arg 2; ext y; rw [t x y]
  conv_lhs => simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if y ∈ f.black then W x y else 0)]
  rw [← Finset.sum_add_distrib]
  let V (x : Site) := ∑ y ∈ N x, (g x y + g y x)
  have bb : f.support.filter (· ∈ f.black) = f.black := by
    ext x
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun a => f.black_subset a
  change _ = ∑ x ∈ f.black, V x
  conv_rhs => rw [← bb, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases bx : x ∈ f.black
  · simp only [bx, ite_true, V, ← Finset.sum_add_distrib]
    rw [s x (fun y => g x y + g y x)]
    apply Finset.sum_congr rfl
    intro y _
    have iff : x ∈ N y ↔ y ∈ N x := ⟨sym,sym⟩
    by_cases a : y ∈ N x <;> simp [W,iff,a]
  · simp [bx]

def boundary := ∑ x ∈ f.black, (f.opps x).card

theorem sum_opps : ∑ x ∈ f.support, (f.opps x).card = 2 * f.boundary := by
  have h := f.sum_mixed f.opps (fun _ => Finset.Subset.refl _) (fun a => f.opps_symm a)
    (fun _ _ => 1)
  simpa [boundary, two_mul, ← Finset.sum_add_distrib, Nat.mul_comm] using h

theorem marks_count : ∑ x ∈ f.black, (f.marks x).card = marksCount w := by
  rw [black, Finset.sum_image f.unique.injOn]
  simp only [marks_card, marksCount]

def extra (x : Site) := if (f.marks x).card = 2 then 3 else 0

theorem sum_extra : ∑ x ∈ f.support, f.extra x = 3 * doubleCount w := by
  have eq : ∑ x ∈ Finset.univ.image f.pos, f.extra x = ∑ x ∈ f.support, f.extra x := by
    apply Finset.sum_subset
    · intro x h
      exact Finset.mem_union_left _ h
    intro x _ h
    have no : f.marks x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y a
      obtain ⟨i,rfl,_⟩ := f.mem_marks.mp a
      exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp [extra,no]
  rw [← eq, Finset.sum_image f.unique.injOn]
  simp only [extra,marks_card]
  rw [← Finset.sum_filter]
  simp [doubleCount,Nat.mul_comm]

end FccHP.Fold
