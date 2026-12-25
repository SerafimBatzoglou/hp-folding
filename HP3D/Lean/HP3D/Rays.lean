module

public import HP3D.HaloTarget

/-! Follow the active flags in one direction, with both orientations
included in the flag type. The translates of outward starts, stopped
at their first exit, are pairwise disjoint. -/
@[expose] public section
namespace HP3D.Upper

structure Lines (α : Type) where
  all : Finset α
  move : α → α
  inj : Function.Injective move
  start : Finset α
  finish : Finset α
  starts : start ⊆ all
  ends : finish ⊆ all
  no_in : ∀ x ∈ all, move x ∉ start
  no_out : ∀ x ∈ finish, move x ∉ all
  equal : start.card = finish.card

namespace Lines
variable {α : Type} [DecidableEq α] (L : Lines α)

def front := L.all \ (L.all.image L.move)
def back := L.all.filter fun x => L.move x ∉ L.all

def first := L.front \ L.start
def last := L.back \ L.finish

theorem start_sub : L.start ⊆ L.front := by
  intro x h
  refine Finset.mem_sdiff.mpr ⟨L.starts h,?_⟩
  rintro q
  obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp q
  exact L.no_in y t h

theorem finish_sub : L.finish ⊆ L.back := fun _ h =>
  Finset.mem_filter.mpr ⟨L.ends h,L.no_out _ h⟩

def next (s : Finset α) := (s.image L.move) ∩ L.all

theorem next_card (s : Finset α) :
    (L.next s).card = (s.filter fun x => L.move x ∈ L.all).card := by
  have e : L.next s = (s.filter fun x => L.move x ∈ L.all).image L.move := by
    ext x
    simp only [next,Finset.mem_inter,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,t,rfl⟩,g⟩
      exact ⟨y,⟨t,g⟩,rfl⟩
    rintro ⟨y,⟨t,g⟩,rfl⟩
    exact ⟨⟨y,t,rfl⟩,g⟩
  rw [e,Finset.card_image_of_injective _ L.inj]

theorem first_last : L.first.card = L.last.card := by
  have a := Finset.card_sdiff_add_card_inter L.all (L.all.image L.move)
  rw [Finset.inter_comm,← next,L.next_card] at a
  have b := Finset.card_filter_add_card_filter_not (s := L.all)
    (p := fun i => L.move i ∈ L.all)
  have t : L.front.card = L.back.card := by unfold front back; omega
  rw [first,last,Finset.card_sdiff_of_subset L.start_sub,
    Finset.card_sdiff_of_subset L.finish_sub,t,L.equal]

def reach : ℕ → Finset α
  | 0 => L.start
  | i+1 => L.next (reach i)

theorem mem_reach {i : ℕ} {x : α} :
    x ∈ L.reach (i+1) ↔ (∃ y ∈ L.reach i, L.move y = x) ∧ x ∈ L.all := by
  simp [reach,next]

theorem reach_sub (i : ℕ) : L.reach i ⊆ L.all := by
  cases i with
  | zero => exact L.starts
  | succ i => exact Finset.inter_subset_right

theorem disjoint {i j : ℕ} {x : α} (h : x ∈ L.reach i) (g : x ∈ L.reach j) : i = j := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨⟨u,p,rfl⟩,_⟩ := L.mem_reach.mp g
      exact (L.no_in u (L.reach_sub j p) h).elim
  | succ i ih =>
    obtain ⟨⟨u,p,rfl⟩,_⟩ := L.mem_reach.mp h
    cases j with
    | zero => exact (L.no_in u (L.reach_sub i p) g).elim
    | succ j =>
      obtain ⟨⟨v,q,e⟩,_⟩ := L.mem_reach.mp g
      exact congrArg Nat.succ (ih p (L.inj e ▸ q))

theorem avoid_first (i : ℕ) : L.reach i ⊆ L.all \ L.first := by
  intro x h
  refine Finset.mem_sdiff.mpr ⟨L.reach_sub _ h,fun g => ?_⟩
  obtain ⟨p,q⟩ := Finset.mem_sdiff.mp g
  cases i with
  | zero => exact q h
  | succ i =>
    obtain ⟨⟨u,m,rfl⟩,_⟩ := L.mem_reach.mp h
    exact (Finset.mem_sdiff.mp p).2 (Finset.mem_image.mpr ⟨u,L.reach_sub i m,rfl⟩)

def good (i : ℕ) := L.reach i ∩ L.finish
def bad (i : ℕ) := L.reach i ∩ L.last

theorem split_count (i : ℕ) :
    (L.reach (i+1)).card + ((L.bad i).card + (L.good i).card) = (L.reach i).card := by
  have e : L.bad i ∪ L.good i = (L.reach i).filter (fun x => L.move x ∉ L.all) := by
    ext x
    have u : x ∈ L.reach i → x ∈ L.all := fun h => L.reach_sub i h
    have v : x ∈ L.finish → x ∈ L.back := fun h => L.finish_sub h
    simp only [bad,good,last,back,Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff,
      Finset.mem_inter] at *
    tauto
  have d : Disjoint (L.bad i) (L.good i) := by
    apply Finset.disjoint_left.mpr
    intro x a b
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp a).2).2 (Finset.mem_inter.mp b).2
  rw [← Finset.card_union_of_disjoint d,e,reach,L.next_card]
  exact Finset.card_filter_add_card_filter_not ..

end Lines
end HP3D.Upper
