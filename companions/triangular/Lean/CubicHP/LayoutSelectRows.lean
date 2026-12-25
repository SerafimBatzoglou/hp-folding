module

public import CubicHP.LayoutSelectStep

/-! Split the complete selector into positive branches, one default and the reversed finishing joins. -/
@[expose] public section
namespace CubicHP.Wires.Layout

variable {X : Type} {N : ℕ} (t : Fin N → X) (v : Fin N → Gen X) (a : Gen X)
  (p m : ℕ) (ρ : X → ℕ)

theorem choose_split (cost : ∀ i j, (v i j ρ).rows.length = p)
    (init : ∀ j, (a j ρ).rows.length = p)
    (last : ∀ j, (a j ρ).out = j+p-1)
    (l r : List (Fin N)) (e : l ++ r = List.finRange N) :
    (choose (flags t) v a r (indexBlock p m l.length) ρ).rows =
      r.flatMap (leftRows t v p m ρ) ++ (a (indexBlock p m N) ρ).rows ++
        r.reverse.flatMap (rightRows t p m ρ) := by
  induction r generalizing l with
  | nil =>
    have h := congrArg List.length e
    simp at h
    simp only [choose,h,List.flatMap_nil,List.reverse_nil,List.nil_append,List.append_nil]
  | cons i r ih =>
    have len := congrArg List.length e
    rw [List.length_append,List.length_cons,List.length_finRange] at len
    have pos : l.length = i.val := by
      have b : l.length < (l ++ i::r).length := by simp
      have q : (l ++ i::r)[l.length] = i := by simp
      have h := congrArg Fin.val q
      simp only [e,List.getElem_finRange,Fin.val_cast] at h
      exact h
    have tail := ih (l ++ [i]) (by simp [e])
    rw [List.length_append,List.length_singleton,pos] at tail
    rw [pos,choose_step t v a p m ρ i r (by omega) cost init last,tail]
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
      List.append_assoc]

theorem select_rows (cost : ∀ i j, (v i j ρ).rows.length = p)
    (init : ∀ j, (a j ρ).rows.length = p)
    (last : ∀ j, (a j ρ).out = j+p-1) :
    (choose (flags t) v a (List.finRange N) m ρ).rows =
      (List.finRange N).flatMap (leftRows t v p m ρ) ++ (a (indexBlock p m N) ρ).rows ++
        (List.finRange N).reverse.flatMap (rightRows t p m ρ) := by
  have h := choose_split t v a p m ρ cost init last [] (List.finRange N) rfl
  simpa only [List.length_nil,indexBlock,Nat.zero_mul,Nat.add_zero] using h

end CubicHP.Wires.Layout
