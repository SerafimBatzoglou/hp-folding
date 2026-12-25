module

public import SquareFold.MassScan

/-! Long X populations force extra payment for every positive Y part.
A row reaches either the second-part bound or the full tail bound. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {H M E F B C G l r : ℤ}

theorem wide_row (x : Parts xs H) (e : E ≤ (xs.sum:ℤ))
    (y : ℕ) (yp : 0 < y) (ym : (y:ℤ) ≤ M) (ord : M ≤ H) :
    2*(y:ℤ)+min ((xs.length:ℤ)-2) (E-H-M) ≤ (rowMins y xs:ℤ) := by
  by_cases big : ∃ z ∈ xs, y ≤ z
  · obtain ⟨z,m,h⟩ := big
    have a := x.cap z m
    obtain ⟨s,t,rfl⟩ := List.append_of_mem m
    have sub (i : ℕ) (p : i ∈ s++t) : i ∈ s++z::t := by simp at p ⊢; tauto
    have b : Parts (s++t) H := ⟨fun _ k => x.pos _ (sub _ k),fun _ k => x.cap _ (sub _ k)⟩
    have u := row y yp b
    have v := row_min (y-1) (peel (s++t))
    have := b.rest
    have rowEq : rowMins y (s++z::t) = y + rowMins y (s++t) := by
      simp only [rowMins,List.map_append,List.map_cons,List.sum_append,List.sum_cons,min_eq_left h]
      omega
    rw [rowEq]
    simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons] at *
    omega
  have eq : xs.map (min y) = xs := by
    apply List.map_congr_left (f := min y) (g := id) (l := xs) _ |>.trans (List.map_id _)
    intro z h
    exact min_eq_right (lt_of_not_ge (fun a => big ⟨z,h,a⟩)).le
  rw [rowMins,eq]
  omega

theorem wide_rows (x : Parts xs H) (t : Parts ys M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) (ord : M ≤ H) :
    2*F+min ((xs.length:ℤ)-2) (E-H-M)*ys.length ≤ (runPairs xs ys:ℤ) := by
  rw [run_flip]
  apply le_trans (b := 2*(ys.sum:ℤ)+min ((xs.length:ℤ)-2) (E-H-M)*ys.length) (by omega)
  clear f
  induction ys with
  | nil => simp [runPairs]
  | cons y ys ih =>
    have s := wide_row x e y (t.pos y (by simp)) (t.cap y (by simp)) ord
    have i := ih ⟨fun _ h => t.pos _ (List.mem_cons_of_mem _ h),
      fun _ h => t.cap _ (List.mem_cons_of_mem _ h)⟩
    simp only [runPairs,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at i ⊢
    linarith only [i,s]

theorem wide_accept (x : Parts xs H) (t : Parts ys M)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - xs.length*(ys.length:ℤ) ≤ B)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (cost : C ≤ 8*G) : wideFail B H M E F l r C = false := by
  simp only [wideFail,decide_eq_false_iff_not]
  rintro ⟨ord,pos,extra,high,lo,hi⟩
  have p : 2 ≤ xs.length := x.many (by omega) (by omega)
  have q : 2 ≤ ys.length := t.many (by omega) (by omega)
  have sum := wide_rows x t e f ord
  rcases le_total (E-H-M) ((xs.length:ℤ)-2) with i|i
  · rw [min_eq_right i] at sum
    have z := mul_nonneg (show 0 ≤ E-H-M by omega) (show 0 ≤ (ys.length:ℤ)-2 by omega)
    linarith only [hi,cost,ordinary,posted,z,sum]
  rw [min_eq_left i] at sum
  have z := mul_nonneg (show 0 ≤ (xs.length:ℤ)-2 by omega) (show 0 ≤ (ys.length:ℤ)-2 by omega)
  linarith only [lo,cost,posted,gap,sum,z]

end SquareFold.Large.Parts
