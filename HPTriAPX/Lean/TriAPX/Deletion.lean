module
public import TriAPX.Alignment

/-! Exact deletion estimate. Charge the adjacent left and right halves
of a group to separate copies of the set of positions without a fixed pair.
Both thresholds advance monotonically on their own copies. -/
@[expose] public section
namespace TriAPX.Alignment
open Finset

variable {α : Type} {s : ℕ → α} {n : ℕ} {M : Pairs}

theorem charge (h : Alignment s n M) (sync : Sync s n)
    {S : Pairs} (sub : S ⊆ M) {l r : ℕ}
    (good : ∀ a ∈ S, l ≤ a.1 ∧ r ≤ a.2 ∧ a.1 < a.2) :
    16 * S.card ≤ (available (holes n M) l).card + (available (holes n M) r).card := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,low⟩ := exists_min_image S Prod.fst ne
    obtain ⟨le,re,lt⟩ := good a ha
    let A := S.filter fun b => b.1 < a.2
    let J := S.filter fun b => ¬b.1 < a.2
    have sa : A ⊆ S := filter_subset ..
    have sj : J ⊆ S := filter_subset ..
    have aa : a ∈ A := mem_filter.mpr ⟨ha,lt⟩
    have count : A.card + J.card = S.card := card_filter_add_card_filter_not _
    have pos := card_pos.mpr (show A.Nonempty from ⟨a,aa⟩)
    have small : J.card < S.card := by omega
    obtain ⟨d,hd,high⟩ := exists_max_image A Prod.snd ⟨a,aa⟩
    have ad := high a aa
    have dn := (h.size d (sub (sa hd))).2
    have dm := (mem_filter.mp hd).2
    have useA := sync a.1 a.2 (d.2+1) lt (by omega) (by omega) A (h.sub (sa.trans sub))
      (fun b hb => ⟨low b (sa hb),(mem_filter.mp hb).2,
        h.nondecreasing (sub ha) (sub (sa hb)) (low b (sa hb)),Nat.lt_succ_of_le (high b hb)⟩)
    have first := debit le lt.le (T := holes n M)
      (fun _ x y => h.gap (sub ha) lt x y.le)
    have last := debit re (show a.2 ≤ d.2+1 by omega) (T := holes n M)
      (fun _ x y => h.gap (sub (sa hd)) (by omega) (by omega) (by omega))
    have more : ∀ b ∈ J, a.2 ≤ b.1 ∧ d.2+1 ≤ b.2 ∧ b.1 < b.2 := by
      intro b hb
      have b0 := (mem_filter.mp hb).2
      have strict := h.strict d (sub (sa hd)) b (sub (sj hb))
        (by intro eq; rw [eq] at dm; contradiction)
      have := good b (sj hb)
      omega
    have recBound := charge h sync (sj.trans sub) more
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact Nat.zero_le _
termination_by S.card
decreasing_by exact small

theorem forward (h : Alignment s n M) (sync : Sync s n) :
    8 * (M.filter fun e => e.1 < e.2).card ≤ (holes n M).card := by
  have t := h.charge sync (l := 0) (r := 0)
    (filter_subset (fun e => e.1 < e.2) M)
    (fun _ ha => ⟨Nat.zero_le _,Nat.zero_le _,(mem_filter.mp ha).2⟩)
  have b : available (holes n M) 0 ⊆ holes n M := filter_subset ..
  have := card_le_card b
  omega

theorem backward (h : Alignment s n M) (sync : Sync s n) :
    8 * (M.filter fun e => e.2 < e.1).card ≤ (holes n M).card := by
  have t := h.rev.forward sync
  have same : holes n (M.image Prod.swap) = holes n M := by
    ext i
    have eq : (i,i) ∈ M.image Prod.swap ↔ (i,i) ∈ M := by
      constructor
      · intro v
        obtain ⟨a,ha,he⟩ := mem_image.mp v
        have u := congrArg Prod.swap he
        rw [Prod.swap_swap] at u
        change a = (i,i) at u
        exact u ▸ ha
      exact fun v => mem_image.mpr ⟨(i,i),v,rfl⟩
    simp only [holes,mem_filter,eq]
  rw [same,filter_image,card_image_of_injective _ Prod.swap_injective] at t
  exact t

theorem split_size (h : Alignment s n M) :
    (holes n M).card + M.card = n + (M.filter fun e => e.1 < e.2).card +
      (M.filter fun e => e.2 < e.1).card := by
  let D := M.filter fun e => e.1 = e.2
  let T := (range n).filter fun i => (i,i) ∈ M
  have eq : D.card = T.card := by
    refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨u,v⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_range.mpr (h.size e u).1,by
        have a : (e.1,e.1) = e := Prod.ext rfl v
        rw [a]
        exact u⟩
    · intro e he d hd v
      exact Prod.ext v ((mem_filter.mp he).2.symm.trans (v.trans (mem_filter.mp hd).2))
    intro i hi
    exact ⟨(i,i),mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩,rfl⟩
  have sum : T.card + (holes n M).card = n := by
    simpa only [T,holes,card_range] using
      (card_filter_add_card_filter_not (s := range n) (fun i => (i,i) ∈ M))
  have rest := card_filter_add_card_filter_not (s := M) (fun e => e.1 < e.2)
  have div := card_filter_add_card_filter_not (s := M.filter fun e => ¬e.1 < e.2)
    (fun e => e.2 < e.1)
  have a : ((M.filter fun e => ¬e.1 < e.2).filter fun e => e.2 < e.1) =
      M.filter fun e => e.2 < e.1 := by
    ext e
    by_cases he : e ∈ M <;> simp [he]; omega
  have b : ((M.filter fun e => ¬e.1 < e.2).filter fun e => ¬e.2 < e.1) = D := by
    ext e
    by_cases he : e ∈ M <;> simp [D,he]; omega
  rw [a,b] at div
  omega

/-- At most four thirds of the number of omissions fail to match
their own index. No additive rounding loss. -/
theorem deletion (h : Alignment s n M) (sync : Sync s n) :
    3 * (holes n M).card ≤ 4 * (n - M.card) := by
  have := h.split_size
  have := h.forward sync
  have := h.backward sync
  omega

end TriAPX.Alignment
