module

public import SquareFold.BinMinimum

/-! A second concentration bound. The two largest remaining Y
parts together hold at most seventeen sites after peeling. -/
@[expose] public section
namespace SquareFold.Large
variable {xs ys : List ℕ} {h c E F : ℤ}

private theorem excess_cases (t : ℕ) {K : ℕ} (h : PairLimit ys K) :
    let z := rowMins t ys
    z = ys.sum ∨ (∃ y ∈ ys, t ≤ y ∧ t ≤ z ∧ z+y = ys.sum+t) ∨
    (2*t ≤ z ∧ ys.sum+2*t ≤ z+K) ∨ 3*t ≤ z := by
  induction ys with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    have p := List.pairwise_cons.mp h
    have z : rowMins t (y::ys) = min t y + rowMins t ys := rfl
    dsimp only
    rw [z,List.sum_cons]
    rcases ih p.2 with all|⟨i,m,g,e,k⟩|⟨e,k⟩|e
    · by_cases a : y ≤ t
      · exact Or.inl (by omega)
      exact Or.inr (Or.inl ⟨y,List.mem_cons_self,by omega,by omega,by omega⟩)
    · by_cases a : y ≤ t
      · exact Or.inr (Or.inl ⟨i,List.mem_cons_of_mem _ m,g,by omega,by omega⟩)
      have := p.1 i m
      exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · by_cases a : y ≤ t
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      exact Or.inr (Or.inr (Or.inr (by omega)))
    exact Or.inr (Or.inr (Or.inr (by omega)))

theorem flex_columns {a b v : ℕ} (cap : ∀ y ∈ ys, y ≤ a) (h : PairLimit ys (a+b : ℕ))
    (f : a+b+v ≤ ys.sum) :
    runPairs xs [a,b,v] ≤ runPairs xs ys := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    apply Nat.add_le_add _ ih
    change min t a + (min t b + (min t v + 0)) ≤ rowMins t ys
    rcases excess_cases t h with e|⟨i,m,_,_,k⟩|⟨_,k⟩|k
    · omega
    · have := cap i m
      omega
    · omega
    omega

theorem three_columns {v : ℕ} (cap : ∀ y ∈ ys, y ≤ 10) (h : PairLimit ys 17)
    (f : 17+v ≤ ys.sum) :
    runPairs xs [10,7,v] ≤ runPairs xs ys := by
  exact flex_columns cap h f

theorem Parts.arc_minimum (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (cy : c ≤ 11) (pair : PairLimit ys 19) (lo : 17 ≤ F-ys.length) :
    (xs.length:ℤ)*ys.length +
      runPairs (packed (E-xs.length).toNat (h-1).toNat) [10,7,(F-ys.length-17).toNat]
      ≤ (runPairs xs ys:ℤ) := by
  have cut : PairLimit (peel ys) 17 := by
    apply List.pairwise_map.mpr
    unfold PairLimit at pair
    exact pair.imp_of_mem fun i j p => by
      have := y.pos _ i
      have := y.pos _ j
      omega
  have cap (i) (m : i ∈ peel ys) : i ≤ 10 := by have := y.peeled_cap i m; omega
  have a := three_columns (xs := peel xs) (v := (F-ys.length-17).toNat)
    cap cut (by have := y.rest; omega)
  have b := packed_min (xs := [10,7,(F-ys.length-17).toNat])
    (F := (E-xs.length).toNat) x.peeled_cap (by have := x.rest; omega)
  rw [run_flip,run_flip [10,7,(F-ys.length-17).toNat]] at b
  have z := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [← Nat.cast_mul]
  omega

theorem Parts.pair_columns {K : ℤ} (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (cy : c ≤ 14) (pos : 2 ≤ c) (enough : 15 ≤ K) (pair : PairLimit ys K) (lo : K-2 ≤ F-ys.length) :
    (xs.length:ℤ)*ys.length +
      runPairs (packed (E-xs.length).toNat (h-1).toNat) [(min c 14-1).toNat,(K-1-min c 14).toNat,(F-ys.length-(K-2)).toNat]
      ≤ (runPairs xs ys:ℤ) := by
  have cut : PairLimit (peel ys) (K-2) := by
    apply List.pairwise_map.mpr
    unfold PairLimit at pair
    exact pair.imp_of_mem fun i j p => by
      have := y.pos _ i
      have := y.pos _ j
      omega
  have cap (i) (m : i ∈ peel ys) : i ≤ (min c 14-1).toNat := by have := y.peeled_cap i m; omega
  have sum : (min c 14-1).toNat+(K-1-min c 14).toNat = (K-2).toNat := by omega
  have a := flex_columns (xs := peel xs) (b := (K-1-min c 14).toNat)
    (v := (F-ys.length-(K-2)).toNat) cap (by rw [sum,Int.toNat_of_nonneg (by omega)]; exact cut) (by have := y.rest; omega)
  have b := packed_min (xs := [(min c 14-1).toNat,(K-1-min c 14).toNat,(F-ys.length-(K-2)).toNat])
    (F := (E-xs.length).toNat) x.peeled_cap (by have := x.rest; omega)
  rw [run_flip,run_flip [(min c 14-1).toNat,(K-1-min c 14).toNat,(F-ys.length-(K-2)).toNat]] at b
  have z := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [← Nat.cast_mul]
  omega

theorem Parts.wide_minimum (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (cy : c ≤ 14) (pos : 2 ≤ c) (pair : PairLimit ys 23) (lo : 21 ≤ F-ys.length) :
    (xs.length:ℤ)*ys.length +
      runPairs (packed (E-xs.length).toNat (h-1).toNat) [(min c 14-1).toNat,(22-min c 14).toNat,(F-ys.length-21).toNat]
      ≤ (runPairs xs ys:ℤ) := by
  simpa only [show (23:ℤ)-1 = 22 by decide,show (23:ℤ)-2 = 21 by decide] using
    x.pair_columns y e f cy pos (by decide : (15:ℤ) ≤ 23) pair lo

end SquareFold.Large
