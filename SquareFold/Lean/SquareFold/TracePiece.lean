module

public import SquareFold.TraceRoom

/-! In a balanced run take the first k centers and all partner
tokens after rank k. For k > 0 the kth partner itself separates
the two selected groups. -/
@[expose] public section
namespace SquareFold.Alignment

theorem sub_centers (L : List Token) : ((xs L).map Sum.inl).Sublist L := by
  induction L with
  | nil => exact .slnil
  | cons t L ih =>
    cases t with
    | inl x => exact ih.cons_cons _
    | inr y => exact ih.cons _

theorem sub_partners (L : List Token) : ((ys L).map Sum.inr).Sublist L := by
  induction L with
  | nil => exact .slnil
  | cons t L ih =>
    cases t with
    | inl x => exact ih.cons _
    | inr y => exact ih.cons_cons _

def segment (L : List Token) (k : ℕ) : List Token :=
  ((xs L).take k).map Sum.inl ++ ((ys L).drop k).map Sum.inr

variable {L : List Token}

theorem trace_zero (x : ℤ) (h : Balanced L) :
    Trace (.inl x::L) (.inl x::segment L 0) := by
  cases L with
  | nil => exact trace_left (X := [x]) (List.Sublist.refl _)
  | cons t R =>
    cases t with
    | inr y =>
      have g := h.1 [.inr y] R rfl
      rw [net_y,net_nil] at g
      omega
    | inl y =>
      exact trace_gap (A := [.inl x]) (X := [x]) (List.Sublist.refl _) (sub_partners R) (.inl y)

theorem trace_segment (x : ℤ) (h : Balanced L) {k : ℕ} (a : k ≤ (ys L).length) :
    Trace (.inl x::L) (.inl x::segment L k) := by
  cases k with
  | zero => exact trace_zero x h
  | succ i =>
    obtain ⟨A,B,e,f⟩ := split_partner (List.getElem?_eq_getElem (show i < (ys L).length from a))
    have q := h.due e
    have l : xs L = xs A ++ xs B := by rw [e,xs,List.filterMap_append]; rfl
    have r : (ys L).drop (i+1) = ys B := by
      conv => lhs; rw [e,ys,List.filterMap_append]
      change ((ys A) ++ _ :: ys B).drop (i+1) = _
      rw [List.drop_append,f,show i+1-i=1 by omega,List.drop_eq_nil_of_le (by omega : (ys A).length ≤ i+1)]
      rfl
    have c := ((List.take_sublist (i+1) (xs A)).map (Sum.inl (β := ℤ))).trans (sub_centers A)
    rw [segment,r,l,List.take_append_of_le_length (by omega : i+1 ≤ (xs A).length)]
    conv => lhs; rw [e]
    exact trace_gap (A := .inl x :: A) (X := x :: (xs A).take (i+1)) (c.cons_cons _) (sub_partners B) _

end SquareFold.Alignment
