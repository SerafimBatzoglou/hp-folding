module

public import CubicHP.ClockPattern

/-! Read fixed-length blocks directly in the list compiler. -/
@[expose] public section
namespace CubicHP

theorem flat_at {α β : Type} {l : List α} {f : α → List β} {n i j : ℕ}
    {x : α} (len : ∀ a, (f a).length = n)
    (hi : l[i]? = some x) (hj : j < n) : (l.flatMap f)[n*i+j]? = (f x)[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp at hi
      subst t
      rw [Nat.mul_zero,zero_add,List.getElem?_append_left (by rwa [len])]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [len]; omega),len,
        show n*i+n+j-n = n*i+j by omega]
      exact ih hi

theorem fin_at {n : ℕ} (i : Fin n) : (List.finRange n)[i.val]? = some i := by
  refine List.getElem?_eq_some_iff.mpr ⟨by simp,?_⟩
  rw [List.getElem_finRange]
  rfl

variable {M w : ℕ} {hit : Fin M → Fin w → Fin 6 → Bool}

theorem schedule_at (i : Fin M) {j : ℕ} (hj : j < K w) :
    (schedule hit)[K w*i.val+j]? = (packet (hit i))[j]? :=
  flat_at (f := fun a => packet (hit a)) (fun _ => packet_length _) (fin_at i) hj

def slot (i : Fin w) (k : Fin 6) := 4 + (6*i.val+k.val)

theorem slot_lt (i : Fin w) (k : Fin 6) : slot i k < K w := by
  unfold slot K
  omega

theorem packet_slot (f : Fin w → Fin 6 → Bool) (i : Fin w) (k : Fin 6) :
    (packet f)[slot i k]? = some ⟨2,f i k⟩ := by
  have eq : preamble.length = 4 := rfl
  rw [packet,slot,List.getElem?_append_right (by rw [eq]; omega),eq,Nat.add_sub_cancel_left]
  rw [flat_at (n := 6) (i := i.val) (j := k.val) (by simp) (fin_at i) k.isLt]
  rw [List.getElem?_ofFn,dite_eq_left k.isLt]

end CubicHP
