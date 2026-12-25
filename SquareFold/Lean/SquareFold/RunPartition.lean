module

public import SquareFold.GapRuns

/-! Remove the first site of every positive run. If both lists
have at least two parts, twice the run sum minus the number of
pairs of parts pays twice the smaller total. -/
@[expose] public section
namespace SquareFold.Large

def peel (xs : List ℕ) := xs.map fun x => x-1

structure Parts (xs : List ℕ) (v : ℤ) : Prop where
  pos : ∀ x ∈ xs, 0 < x
  cap : ∀ x ∈ xs, (x:ℤ) ≤ v

namespace Parts
variable {xs ys : List ℕ} {v : ℤ}

theorem many (h : Parts xs v) (big : v < (xs.sum:ℤ)) (pos : 0 ≤ v) : 2 ≤ xs.length := by
  match xs with
  | [] => simp at big; omega
  | [x] =>
    have := h.cap x (by simp)
    simp at big
    omega
  | _::_::_ => simp

theorem rest (h : Parts xs v) : (peel xs).sum + xs.length = xs.sum := by
  have z := h.pos
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := ih (fun i m => z i (List.mem_cons_of_mem _ m))
    have := z x (by simp)
    simp only [peel,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem row (x : ℕ) (big : 0 < x) (h : Parts ys v) :
    rowMins x ys = ys.length + rowMins (x-1) (peel ys) := by
  have z := h.pos
  clear h
  induction ys with
  | nil => simp [rowMins,peel]
  | cons y ys ih =>
    have := ih (fun i m => z i (List.mem_cons_of_mem _ m))
    have := z y (by simp)
    simp only [peel,rowMins,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem lower (l : Parts xs v) (r : Parts ys v) :
    xs.length*ys.length + min (peel xs).sum (peel ys).sum ≤ runPairs xs ys := by
  have e : runPairs xs ys = xs.length*ys.length + runPairs (peel xs) (peel ys) := by
    have z := l.pos
    clear l
    induction xs with
    | nil => simp [runPairs,peel]
    | cons x xs ih =>
      have := ih (fun i m => z i (List.mem_cons_of_mem _ m))
      have := row x (z x (by simp)) r
      simp only [peel,runPairs,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
        one_mul] at *
      omega
  rw [e]
  exact Nat.add_le_add_left (runs_min _ _) _

theorem budget (l : Parts xs v) (r : Parts ys v) (pos : 0 ≤ v)
    (left : v < (xs.sum:ℤ)) (right : v < (ys.sum:ℤ)) :
    2 * min (xs.sum:ℤ) (ys.sum:ℤ) + xs.length*(ys.length:ℤ) ≤
      2*(runPairs xs ys:ℤ) := by
  have p := l.many left pos
  have q := r.many right pos
  have x := Nat.mul_le_mul_left xs.length q
  have y := Nat.mul_le_mul_right ys.length p
  have z := lower l r
  have := l.rest
  have := r.rest
  rw [← Nat.cast_mul]
  omega

end Parts
end SquareFold.Large

namespace SquareFold.Units
open SquareHP Large

theorem bins_parts {R : Finset ℤ} {f : ℤ → ℕ} {v : ℤ}
    (h : ∀ z ∈ R, (f z:ℤ) ≤ v) : Parts (bins R f) v := by
  constructor
  · intro x i
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp i
    rw [Finset.mem_sort] at m
    exact (Finset.mem_filter.mp m).2
  intro x i
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp i
  rw [Finset.mem_sort] at m
  exact h _ (Finset.mem_filter.mp m).1

theorem Peaks.partition {w : Word} {A B : Finset (Idx w)} {rev : Bool} {v : ℤ}
    (h : Peaks rev A B v) (pos : 0 ≤ v)
    (left : v < ((isolated A B).card:ℤ)) (right : v < ((isolated B A).card:ℤ)) :
    let xs := lengthsX rev A B
    let ys := lengthsY rev A B
    2 * min ((isolated A B).card:ℤ) ((isolated B A).card:ℤ) + xs.length*(ys.length:ℤ) ≤
      2*(runPairs xs ys:ℤ) := by
  have a : v < A.card := left.trans_le (Int.ofNat_le.mpr (Finset.card_filter_le _ _))
  have b : v < B.card := right.trans_le (Int.ofNat_le.mpr (Finset.card_filter_le _ _))
  have x := totalX rev A B (by omega)
  have y := totalY rev A B (by omega)
  have l : Parts (lengthsX rev A B) v :=
    bins_parts fun i m => by have := h.1 i m; omega
  have r : Parts (lengthsY rev A B) v :=
    bins_parts fun i m => by have := h.2 i m; omega
  rw [← x] at left
  rw [← y] at right
  dsimp only
  rw [← x,← y]
  exact l.budget r pos left right

end SquareFold.Units
