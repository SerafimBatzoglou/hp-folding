module

public import SquareFold.LongLimit

/-! A larger Y total can be used even if the X total does not
reach the common cap. The X cap is then kept separately. -/
@[expose] public section
namespace SquareFold.Large

theorem unequal_nat {xs ys : List ℕ} {H M h t : ℕ}
    (x : ∀ i ∈ xs, i ≤ H) (y : ∀ i ∈ ys, i ≤ M) (order : H ≤ M)
    (e : H+t ≤ xs.sum) (f : M+h ≤ ys.sum) (hi : h ≤ H) :
    xs.sum+h+min h t ≤ runPairs xs ys := by
  have add : xs.sum+rowMins h xs ≤ runPairs xs ys := by
    clear e
    induction xs with
    | nil => simp [rowMins,runPairs]
    | cons a l ih =>
      have := ih (fun i m => x _ (List.mem_cons_of_mem _ m))
      have := double_row y f ((x a (by simp)).trans order)
      simp only [runPairs,rowMins,List.map_cons,List.sum_cons] at *
      omega
  have := double_row x e hi
  omega

theorem unequal {xs ys : List ℕ} {H M h E : ℤ}
    (x : Parts xs H) (y : Parts ys M) (order : H ≤ M)
    (e : E ≤ (xs.sum:ℤ)) (f : M+h ≤ (ys.sum:ℤ)) (hi : h ≤ H)
    (pos : 0 ≤ h) (long : H ≤ E) :
    (xs.sum:ℤ)+h+min h (E-H) ≤ (runPairs xs ys:ℤ) := by
  have := unequal_nat (xs := xs) (ys := ys)
    (H := H.toNat) (M := M.toNat) (h := h.toNat) (t := (E-H).toNat)
    (fun i m => by have := x.cap i m; omega)
    (fun i m => by have := y.cap i m; omega)
    (by omega) (by omega) (by omega) (by omega)
  omega

end SquareFold.Large

namespace SquareFold.Middle

def firstCapX (W x y : ℤ) := max (W-1-y) ((W-1+x)/2)

def reserveY (q y J L H M : ℤ) := min H (L-q-longLimit q y J-M)

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle Large
variable {w : Word} {s t : Finset (Idx w)} {m W v : ℤ} {rev : Bool}

theorem Priority.left_cap (h : Priority rev s t v) (low : v < W) (wt : W ≤ t.card) :
    Parts (lengthsX rev s t) (firstCapX W (s.card-units s) (t.card-units t)) := by
  apply bins_parts
  intro y i
  have b := h.1 y i
  have := limits s
  unfold bestRun bonus at b
  unfold firstCapX
  omega

theorem CompletePrices.unequal (h : CompletePrices s t v) (d : Disjoint s t)
    (mp : 0 < m) (ms : m ≤ s.card) (mt : m ≤ t.card) (low : v < W) (size : W ≤ m)
    (big : 7 ≤ most s t) (dense : most s t + 2 ≤ (t.card:ℤ)-units t) :
    let q := most s t
    let J := j m s.card t.card (2*W-1) (units t) (units s)
    let x := (s.card:ℤ)-units s
    let y := (t.card:ℤ)-units t
    let M := runCeiling m W x y
    let H := firstCapX W x y
    let a := reserveY q y J t.card H M
    ∀ I : ℤ, I ≤ twiceCount s t →
      let E := (s.card:ℤ)-2*q+I
      H ≤ M → H ≤ E → 0 ≤ a →
        q^2+q+6*(E+a+min a (E-H)) ≤ 3*(4*q+2*m-J)+6*I := by
  intro q J x y M H a I ih E order l pos
  have g := h.isolation d mp ms mt low size big dense
  obtain ⟨r,eq⟩ : ∃ r, q = population s t r := by
    rcases max_choice (population s t false) (population s t true) with b|b
    · exact ⟨false,b⟩
    exact ⟨true,b⟩
  have P := h.2 r
  have p : Parts (lengthsX r s t) H := P.left_cap low (size.trans mt)
  have k : Parts (lengthsY r s t) M := bins_parts fun i e => by
    have := bestRun_cap (P.2 i e) low (size.trans ms)
    unfold M runCeiling x y
    omega
  have u : ((edges s t).card:ℤ) ≤ 2*q := total_most s t
  have Xeq := totalX r s t (by omega)
  have Yeq := totalY r s t (by omega)
  have b : E + twiceCount s t-I ≤ ((lengthsX r s t).sum:ℤ) := by
    unfold E twiceCount
    omega
  have f : M+a ≤ ((lengthsY r s t).sum:ℤ) := by
    unfold a reserveY q y J
    omega
  have z := Large.unequal p k order (by omega : E ≤ _) f (min_le_left _ _) pos l
  have value := posted_cancel d (h.1 r)
  have cost0 : cost s t r ≤ plusCost s t r := by
    unfold plusCost Bonus.supplement Bonus.spare
    omega
  have base : q^2+q ≤ 2*cost s t r + 6*twiceCount s t := by
    rw [eq]
    exact (twice_bounds s t r).2.1 (eq ▸ big)
  have cap : K s t v ≤ 4*q+2*m-J := by
    have e := mul_le_mul_of_nonneg_right (show 2*v+1 ≤ 2*W-1 by omega)
      (show 0 ≤ (units s:ℤ)+units t by omega)
    unfold K J j
    linarith only [e,u]
  omega

end SquareFold.Units
