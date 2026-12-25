module

public import FccHP.SplitFamily

/-! Reduce the expanded-formula hypothesis to ordinary cuts on
a family of permutations of the ports of numbered vertices. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

def cut (F : Formula v l) (W : Wiring l D) (u : Occ l → Bool) (z : Fin v) :=
  (broken W u).filter (fun e => F.name e.1 = z)

theorem minority (F : Formula v l) (u : Occ l → Bool) (z : Fin v) :
    ((altered F u).filter (fun x => F.name x = z)).card =
      min (group F u z false).card (group F u z true).card := by
  by_cases h : (group F u z false).card < (group F u z true).card
  · rw [min_eq_left h.le]
    have hv : vote F u z = true := by simp [vote,h]
    apply congrArg Finset.card
    ext x
    simp only [altered,group,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases e : F.name x = z <;> simp [e,hv]
  rw [min_eq_right (le_of_not_gt h)]
  have hv : vote F u z = false := by simp [vote,h]
  apply congrArg Finset.card
  ext x
  simp only [altered,group,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases e : F.name x = z <;> simp [e,hv]

theorem from_cuts (h : ∀ u z,
    min (group F u z false).card (group F u z true).card ≤ (cut F W u z).card) :
    Expands F W := by
  intro u
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun z _ => (minority F u z).le.trans (h u z))
  unfold cut at t
  simpa only [Finset.sum_card_fiberwise_eq_card_filter,Finset.mem_univ,
    Finset.filter_true_of_mem (fun _ _ => trivial)] using t

end FccHP.Clause.Split
