module

public import SquareHP.Intervals

/-! A joint loss bound for expensive ranges, including overlaps. If k
    ordered ranges claim an interval, it must skip at least (k-1)g ranks.
    Cap a single charge at g so that overlap is already paid for. -/
@[expose] public section
namespace SquareHP.Rails.Grid
variable {n k : ℕ} (G : Grid n k)

theorem crowd {J : Finset ℕ} {g d : ℕ}
    (h : ∀ a ∈ J, ∀ b ∈ J, a < b → (b-a)*g ≤ d) :
    J.card * min g (4*d) ≤ 4*d := by
  by_cases small : J.card ≤ 1
  · exact (Nat.mul_le_mul_right _ small).trans (by simp)
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  have pos : J.Nonempty := ⟨x,hx⟩
  obtain ⟨a,u,lo⟩ := J.exists_min_image id pos
  obtain ⟨b,v,hi⟩ := J.exists_max_image id pos
  have sub : J ⊆ Finset.Icc a b :=
    fun i m => Finset.mem_Icc.mpr ⟨lo i m,hi i m⟩
  have c := Finset.card_le_card sub
  rw [Nat.card_Icc] at c
  have many : J.card ≤ (b-a)+(b-a) := by omega
  have r := h a u b v (by omega)
  have e := Nat.mul_le_mul many (min_le_left g (4*d))
  rw [Nat.add_mul] at e
  omega

theorem capped {U : Finset ℕ} {g : ℕ} (high : g ≤ 4*G.charge U) :
    g ≤ ∑ i ∈ U, min g (4*G.cost i) := by
  by_cases a : ∃ i ∈ U, g ≤ 4*G.cost i
  · obtain ⟨i,h,l⟩ := a
    exact (le_of_eq (min_eq_left l).symm).trans (Finset.single_le_sum (f := fun j => min g (4*G.cost j))
      (fun _ _ => Nat.zero_le _) h)
  · push Not at a
    have eq (i) (hi : i ∈ U) : min g (4*G.cost i) = 4*G.cost i := min_eq_right (a i hi).le
    rw [Finset.sum_congr rfl eq,← Finset.mul_sum]
    exact high

theorem overlap_budget {J : Finset ℕ} {U : ℕ → Finset ℕ} {g : ℕ}
    (sub : ∀ j ∈ J, U j ⊆ Finset.range (k-1))
    (high : ∀ j ∈ J, g ≤ 4*G.charge (U j))
    (share : ∀ j ∈ J, ∀ l ∈ J, j < l → ∀ i ∈ U j, i ∈ U l → (l-j)*g ≤ G.cost i) :
    J.card * g ≤ 20*(n-k) := by
  let I := Finset.range (k-1)
  let c := fun i => min g (4*G.cost i)
  have row (j) (hj : j ∈ J) : g ≤ ∑ i ∈ I, if i ∈ U j then c i else 0 := by
    have eq : I.filter (fun i => i ∈ U j) = U j := by
      ext i
      exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨sub j hj h,h⟩⟩
    rw [← Finset.sum_filter,eq]
    exact G.capped (high j hj)
  have col (i) (_hi : i ∈ I) : (∑ j ∈ J, if i ∈ U j then c i else 0) ≤ 4*G.cost i := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    apply crowd
    intro a ha b hb lt
    obtain ⟨u,v⟩ := Finset.mem_filter.mp ha
    obtain ⟨u',v'⟩ := Finset.mem_filter.mp hb
    exact share a u b u' lt i v v'
  have x := Finset.sum_le_sum row
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_comm] at x
  have y := x.trans (Finset.sum_le_sum col)
  rw [← Finset.mul_sum] at y
  have d : (∑ i ∈ I, G.cost i) ≤ 5*(n-k) := G.total
  omega

end SquareHP.Rails.Grid
