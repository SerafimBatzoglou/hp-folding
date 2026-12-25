module

public import FccHP.Panel

/-! On each cut there is a single possible departure color and a single
possible arrival color, even if the walk reverses or changes axial index. -/
@[expose] public section
namespace FccHP.Fold.Panel

variable {w : Word} {f : Fold w} {N : ℕ} (a : f.Panel N)
  {z j k : ℤ} {x y : Site}

/-- Site on row z used by any crossing towards row z+1 in this column. -/
def up (z j : ℤ) := if a.height (z+1) = a.height z then a.outer z j else a.base z j

/-- Site on row z used by any crossing towards row z-1 in this column. -/
def down (z j : ℤ) := if a.height z = a.height (z-1) then a.base z j else a.outer z j

theorem up_pair (z j : ℤ) : a.Pair z j (a.up z j) := by
  unfold up
  split
  · exact .inr rfl
  · exact .inl rfl

theorem down_pair (z j : ℤ) : a.Pair z j (a.down z j) := by
  unfold down
  split
  · exact .inl rfl
  · exact .inr rfl

theorem down_next (z j : ℤ) : a.down (z+1) j = a.base z j + a.forward := by
  rw [down,add_sub_cancel_right]
  rcases a.slope z with h|h
  · rw [ite_eq_left h,a.flat_step h]
  · rw [ite_eq_right (by omega),outer,a.drop_step h,sub_add_cancel]

theorem up_back (z j : ℤ) : a.up (z-1) j = a.base z j + a.backward - a.axis := by
  have eq : a.backward = a.normal + a.axis - a.forward := by rw [← a.frame.sum]; abel
  have h := a.slope (z-1)
  rw [sub_add_cancel] at h
  rw [up,sub_add_cancel,eq]
  rcases h with h|h
  · have e := a.flat_step (z := z-1) (by rwa [sub_add_cancel]) j
    rw [sub_add_cancel] at e
    rw [ite_eq_left h,outer,e]
    abel
  · have e := a.drop_step (z := z-1) (by rwa [sub_add_cancel]) j
    rw [sub_add_cancel] at e
    rw [ite_eq_right (by omega),e]
    abel

theorem up_next (sz : Small N z) (next : Small N (z+1)) (sj : Small N j) (sk : Small N k)
    (pair : a.Pair z j x) (e : a.down (z+1) k ∈ f.opps x) : x = a.up z j := by
  have g := (f.mem_opps.mp e).2
  have l := a.colors sz sj
  have m := a.colors next sk
  rw [down,add_sub_cancel_right] at g
  unfold up
  by_cases h : a.height (z+1) = a.height z
  · rw [ite_eq_left h] at g ⊢
    exact pair.resolve_left (fun r => g (iff_of_true (r.symm ▸ l.1) m.1))
  · rw [ite_eq_right h] at g ⊢
    exact pair.resolve_right (fun r => g (iff_of_false (r.symm ▸ l.2) m.2))

theorem down_back (sz : Small N z) (prev : Small N (z-1)) (sj : Small N j) (sk : Small N k)
    (pair : a.Pair z j x) (e : a.up (z-1) k ∈ f.opps x) : x = a.down z j := by
  have g := (f.mem_opps.mp e).2
  have l := a.colors sz sj
  have m := a.colors prev sk
  rw [up,sub_add_cancel] at g
  unfold down
  by_cases h : a.height z = a.height (z-1)
  · rw [ite_eq_left h] at g ⊢
    exact pair.resolve_right (fun r => g (iff_of_false (r.symm ▸ l.2) m.2))
  · rw [ite_eq_right h] at g ⊢
    exact pair.resolve_left (fun r => g (iff_of_true (r.symm ▸ l.1) m.1))

/-- Complete step rule in the interior. Only the axial index on the
receiving row can vary. -/
theorem step (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (pair : a.Pair z j x) (o : y ∈ f.opps x) :
    a.Pair z j y ∨
    (x = a.up z j ∧ (y = a.down (z+1) j ∨ y = a.down (z+1) (j-1))) ∨
    (x = a.down z j ∧ (y = a.up (z-1) j ∨ y = a.up (z-1) (j+1))) := by
  have m : Small N z := by unfold Small; omega
  have n : Small N j := by unfold Small; omega
  have se := a.sealed m n sj
  rcases se.neighbor pair o with e|e|e
  · exact .inl (.inl e)
  · exact .inl (.inr e)
  right
  have plus (k : ℤ) (t : Small N k) (eq : y = a.down (z+1) k) : x = a.up z j :=
    a.up_next m (by unfold Small; omega) n t pair (eq ▸ o)
  have minus (k : ℤ) (t : Small N k) (eq : y = a.up (z-1) k) : x = a.down z j :=
    a.down_back m (by unfold Small; omega) n t pair (eq ▸ o)
  rcases (a.frame.pairs (a.base z j)).cases e with e|e|e|e
  · have eq : y = a.down (z+1) j := by rw [down_next,e]
    exact .inl ⟨plus _ n eq,.inl eq⟩
  · have eq : y = a.down (z+1) (j-1) := by rw [down_next,base_prev,e]; abel
    exact .inl ⟨plus _ (by unfold Small; omega) eq,.inr eq⟩
  · have eq : y = a.up (z-1) (j+1) := by rw [up_back,base_axial,e]; abel
    exact .inr ⟨minus _ (by unfold Small; omega) eq,.inr eq⟩
  · have eq : y = a.up (z-1) j := by rw [up_back,e]
    exact .inr ⟨minus _ n eq,.inl eq⟩

end FccHP.Fold.Panel
