module

public import SquareFold.SharedParts

/-! Every bin can be bounded by its usual limit plus the excess
of the entire list. A fallback to a previously proved cap is free. -/
@[expose] public section
namespace SquareFold.Large

def shareX (a y h : ℤ) : ℕ :=
  if 15 ≤ y ∧ 27 ≤ a then 4
  else if 14 ≤ y ∧ 29 ≤ a then 5
  else if 14 ≤ y ∧ 27 ≤ a then 6
  else if 15 ≤ y ∧ 26 ≤ a then 7
  else if 14 ≤ y ∧ 26 ≤ a then 9
  else max 1 h.toNat

def shareY (a y c : ℤ) : ℕ :=
  if (15 ≤ y ∧ 28 ≤ a) ∨ (14 ≤ y ∧ 29 ≤ a) then 4
  else if 14 ≤ y ∧ 27 ≤ a then 6
  else if 13 ≤ y ∧ 30 ≤ a then 8
  else if (13 ≤ y ∧ 29 ≤ a) ∨ (14 ≤ y ∧ 25 ≤ a) then 10
  else max 1 c.toNat

theorem shareX_pos (a y h : ℤ) : 0 < shareX a y h := by
  unfold shareX; split_ifs <;> omega

theorem shareY_pos (a y c : ℤ) : 0 < shareY a y c := by
  unfold shareY; split_ifs <;> omega

namespace Parts
variable {xs : List ℕ} {h u : ℤ} {H : ℕ}

theorem no_excess (p : Parts xs h) :
    (excess (max 1 h.toNat) xs).sum = 0 := by
  have e : excess (max 1 h.toNat) xs = xs.map (fun _ => 0) :=
    List.map_congr_left fun x m => by have := p.cap x m; omega
  rw [e]
  simp

theorem cap_excess (p : Parts xs h) (e : ((excess H xs).sum:ℤ) ≤ u) :
    Parts xs (min h (H+u)) := by
  refine ⟨p.pos,fun x i => le_min (p.cap x i) ?_⟩
  have k : x-H ∈ excess H xs := List.mem_map_of_mem i
  obtain ⟨ys,zs,eq⟩ := List.append_of_mem k
  rw [eq,List.sum_append,List.sum_cons] at e
  omega

end Parts
end SquareFold.Large
