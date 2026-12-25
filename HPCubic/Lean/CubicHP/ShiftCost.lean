module

public import CubicHP.Shift

/-! Charge every erased single to an opposing double. There is at
most one hit on a cheap double and at most two on any other. Each
lost single has nominal credit at most eight. -/
@[expose] public section
namespace CubicHP.Ratio.Arm

theorem total_sum (xs : Tags) (f : Tag → ℕ) :
    total f xs = ∑ i ∈ Finset.range xs.length, f (read xs i) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    have shift (i : ℕ) : read (x::xs) (i+1) = read xs i := by simp [read]
    simp_rw [shift]
    rw [← ih]
    simp [total,read,Nat.add_comm]

namespace Shift

def hits (n : ℕ) (xs ys : Tags) (i : ℕ) :=
  (Finset.range n).filter (Hit n xs ys i)

def cost (n : ℕ) (xs ys : Tags) (i j : ℕ) :=
  if Hit n xs ys i j then (read ys j).credit else 0

def earned (n : ℕ) (xs ys : Tags) :=
  ∑ j ∈ Finset.range n, (keep n xs ys j).credit

variable {n i j k : ℕ} {xs ys : Tags}

theorem distinct (b : Clipped n ys) (x : Hit n xs ys i j) (y : Hit n xs ys i k)
    (l : j < k) : i+j+3 = n ∧ i+k+1 = n ∧ (read xs i).spare = false := by
  have := neighbor b x.2.1 y.2.1
  have p := x.2.2
  have q := y.2.2
  have lo : i+j+3 = n := by omega
  have hi : i+k+1 = n := by omega
  refine ⟨lo,hi,?_⟩
  by_contra! sp
  have m : Move n xs ys i := by
    refine ⟨by simpa using sp,by omega,?_,?_⟩
    · rw [show n-i-3 = j by omega]; exact x.2.1
    · rw [show n-i-1 = k by omega]; exact y.2.1
  have := p.2.2 m
  omega

theorem count (b : Clipped n ys) (i : ℕ) :
    8 * (hits n xs ys i).card ≤ (read xs i).fee := by
  let u := hits n xs ys i
  have pair {j k : ℕ} (hj : j ∈ u) (hk : k ∈ u) (l : j ≠ k) :
      (i+j+3 = n ∨ i+j+1 = n) ∧ (read xs i).spare = false := by
    have x := (Finset.mem_filter.mp hj).2
    have y := (Finset.mem_filter.mp hk).2
    rcases lt_or_gt_of_ne l with h|h
    · have d := distinct b x y h
      exact ⟨.inl d.1,d.2.2⟩
    have d := distinct b y x h
    exact ⟨.inr d.2.1,d.2.2⟩
  change 8*u.card ≤ _
  by_cases z : u.Nonempty
  · obtain ⟨j,hj⟩ := z
    have two := (Finset.mem_filter.mp hj).2.1
    have cap : u.card ≤ 2 := by
      have one : (u.erase j).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro k hk l hl
        obtain ⟨kn,km⟩ := Finset.mem_erase.mp hk
        obtain ⟨ln,lm⟩ := Finset.mem_erase.mp hl
        have := (pair km hj kn).1
        have := (pair lm hj ln).1
        have := (pair hj km kn.symm).1
        omega
      rw [Finset.card_erase_of_mem hj] at one
      omega
    have tight : (read xs i).spare → u.card ≤ 1 := by
      intro sp
      apply Finset.card_le_one.mpr
      intro k hk l hl
      by_contra t
      have := (pair hk hl t).2
      simp [sp] at this
    cases e : read xs i with
    | quiet | single => simp [e,Tag.two] at two
    | double h c =>
      rw [e] at tight
      cases c <;> simp [Tag.fee,Tag.spare] at * <;> omega
  rw [Finset.not_nonempty_iff_eq_empty.mp z]
  simp

theorem row (a : Clipped n xs) (b : Clipped n ys) (i : ℕ) :
    (∑ j ∈ Finset.range n, cost n xs ys i j) ≤ (read xs i).fee := by
  simp only [cost,← Finset.sum_filter]
  refine le_trans ?_ (count (xs := xs) b i)
  have bound : (∑ j ∈ hits n xs ys i, (read ys j).credit) ≤
      ∑ _j ∈ hits n xs ys i, 8 := by
    apply Finset.sum_le_sum
    intro j hj
    have r := far_rank a (Finset.mem_filter.mp hj).2
    exact Tag.short (b.ready.fits j) (by simpa using r)
  simpa [Nat.mul_comm,hits] using bound

theorem column (n : ℕ) (xs ys : Tags) (j : ℕ) :
    (read ys j).credit ≤ (keep n ys xs j).credit +
      ∑ i ∈ Finset.range n, cost n xs ys i j := by
  unfold keep
  split
  · rename_i d
    obtain ⟨i,h,m⟩ := d
    have e := Finset.single_le_sum (f := fun i => cost n xs ys i j)
      (fun _ _ => Nat.zero_le _) h
    rw [cost,ite_eq_left m] at e
    omega
  omega

theorem one_side (a : Clipped n xs) (b : Clipped n ys) :
    total Tag.credit ys ≤ earned n ys xs + total Tag.fee xs := by
  have r := Finset.sum_le_sum (s := Finset.range n) (fun j _ => column n xs ys j)
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun j i => cost n xs ys i j)] at r
  rw [total_sum,total_sum,b.size,a.size]
  exact r.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => row a b i)) _)

theorem gross (a : Clipped n xs) :
    total Tag.net xs + total Tag.fee xs = total Tag.credit xs := by
  rw [total_sum,total_sum,total_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Tag.split_fee (a.ready.fits i)

theorem paid (a : Clipped n xs) (b : Clipped n ys) :
    total Tag.net xs + total Tag.net ys ≤ earned n xs ys + earned n ys xs := by
  have := one_side a b
  have := one_side b a
  have := gross a
  have := gross b
  omega

end Shift
end CubicHP.Ratio.Arm
