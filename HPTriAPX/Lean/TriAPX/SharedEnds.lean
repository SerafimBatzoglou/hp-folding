module
public import TriAPX.LocalUnit

/-! One-page periodic links after contracting each local disk.
The two endpoints must be distinct within each edge but arbitrarily
many edges may share a vertex. Count distinct starts and finishes. -/
@[expose] public section
namespace TriAPX
open Finset

structure Arches (S : Pairs) (p : ℕ) : Prop where
  order : ∀ a ∈ S, a.1 < a.2
  period : ∀ a ∈ S, ∃ k : ℕ, a.2 = a.1 + k*p
  nested : ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → b.1 < a.2 → b.2 ≤ a.2

namespace Arches
variable {S T : Pairs} {p : ℕ}

theorem restrict (h : Arches S p) (sub : T ⊆ S) : Arches T p where
  order a ha := h.order a (sub ha)
  period a ha := h.period a (sub ha)
  nested a ha b hb := h.nested a (sub ha) b (sub hb)

theorem starts {S : Pairs} (h : Arches S p) {l r : ℕ}
    (bound : ∀ a ∈ S, l ≤ a.1 ∧ a.2 ≤ r) :
    (S.image Prod.fst).card*p ≤ r-l := by
  by_cases n : S.Nonempty
  · obtain ⟨a,ha,best⟩ := exists_min_image S Prod.fst n
    let I := (S.erase a).filter fun b => a.1 < b.1 ∧ b.1 < a.2
    let J := (S.erase a).filter fun b => a.2 ≤ b.1
    have si : I ⊆ S.erase a := filter_subset ..
    have sj : J ⊆ S.erase a := filter_subset ..
    have less := card_erase_lt_of_mem ha
    have cover : S.image Prod.fst ⊆ insert a.1 (I.image Prod.fst ∪ J.image Prod.fst) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      have := best b hb
      by_cases eq : b.1 = a.1
      · exact mem_insert.mpr (.inl eq)
      have e := mem_erase.mpr ⟨show b ≠ a from fun ne => eq (congrArg Prod.fst ne),hb⟩
      apply mem_insert_of_mem
      rcases lt_or_ge b.1 a.2 with m|m
      · exact mem_union_left _ (mem_image_of_mem Prod.fst
          (show b ∈ I from mem_filter.mpr ⟨e,by omega,m⟩))
      exact mem_union_right _ (mem_image_of_mem Prod.fst
        (show b ∈ J from mem_filter.mpr ⟨e,m⟩))
    have size : (S.image Prod.fst).card ≤
        (I.image Prod.fst).card + (J.image Prod.fst).card + 1 :=
      (card_le_card cover).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
    have bi : ∀ b ∈ I, a.1+1 ≤ b.1 ∧ b.2 ≤ a.2 := by
      intro b hb
      obtain ⟨e,m,t⟩ := mem_filter.mp hb
      exact ⟨m,h.nested a ha b (mem_erase.mp e).2 m t⟩
    have bj : ∀ b ∈ J, a.2 ≤ b.1 ∧ b.2 ≤ r :=
      fun b hb => ⟨(mem_filter.mp hb).2,(bound _ (mem_erase.mp (sj hb)).2).2⟩
    have inner := starts (h.restrict (si.trans (erase_subset ..))) bi
    have rest := starts (h.restrict (sj.trans (erase_subset ..))) bj
    obtain ⟨k,eq⟩ := h.period a ha
    have := h.order a ha
    have := bound a ha
    have t : (I.image Prod.fst).card < k := by
      by_contra no
      have := Nat.mul_le_mul_right p (le_of_not_gt no)
      omega
    have u := Nat.mul_le_mul_right p (show (I.image Prod.fst).card+1 ≤ k from t)
    have v := Nat.mul_le_mul_right p size
    rw [Nat.succ_mul] at u
    rw [Nat.succ_mul,Nat.add_mul] at v
    omega
  simp [not_nonempty_iff_eq_empty.mp n]
termination_by S.card
decreasing_by
  · exact lt_of_le_of_lt (card_le_card si) less
  exact lt_of_le_of_lt (card_le_card sj) less

def reflect (r : ℕ) (a : ℕ × ℕ) := (r-a.2,r-a.1)

theorem finishes (h : Arches S p) {r : ℕ} (bound : ∀ a ∈ S, a.2 ≤ r) :
    (S.image Prod.snd).card*p ≤ r := by
  have flip : Arches (S.image (reflect r)) p := by
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      have := bound b hb
      have := h.order b hb
      simp only [reflect]
      omega
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk⟩ := h.period b hb
      have := bound b hb
      exact ⟨k,by simp only [reflect]; omega⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := h.order a ha
    have := h.order b hb
    have := bound a ha
    have := bound b hb
    have := h.nested b hb a ha
    simp only [reflect]
    omega
  have b : ∀ a ∈ S.image (reflect r), 0 ≤ a.1 ∧ a.2 ≤ r := by
    intro a ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact ⟨Nat.zero_le _,Nat.sub_le ..⟩
  have sub : S.image Prod.snd ⊆ ((S.image (reflect r)).image Prod.fst).image (r - ·) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mem_image_of_mem Prod.fst (mem_image_of_mem _ ha),
      Nat.sub_sub_self (bound a ha)⟩
  exact (Nat.mul_le_mul_right p ((card_le_card sub).trans card_image_le)).trans
    ((flip.starts b).trans (Nat.sub_le ..))

def touched (S : Pairs) := S.image Prod.fst ∪ S.image Prod.snd

theorem count (h : Arches S p) {m : ℕ} (bound : ∀ a ∈ S, a.2 < m) :
    (touched S).card*p ≤ 2*(m-1) := by
  have a := h.starts (l := 0) (r := m-1)
    (fun e he => ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (bound e he)⟩)
  have b := h.finishes (r := m-1) (fun e he => Nat.le_sub_one_of_lt (bound e he))
  have c := Nat.mul_le_mul_right p (card_union_le (S.image Prod.fst) (S.image Prod.snd))
  rw [Nat.add_mul] at c
  unfold touched
  omega

end Arches
end TriAPX
