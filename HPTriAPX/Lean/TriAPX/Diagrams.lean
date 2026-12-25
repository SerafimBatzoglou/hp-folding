module
public import TriAPX.Deletion
public import Mathlib.Data.Fintype.Pi

/-! Enumerate increasing partial matches using two subsets of the
index interval. This same enumeration can test both adjacent intervals
inside a word and common subsequences of two different words. -/
@[expose] public section
namespace TriAPX.Code
open Finset

def Chain (M : Pairs) : Prop :=
  ∀ e ∈ M, ∀ d ∈ M, e ≠ d →
    (e.1 < d.1 ∧ e.2 < d.2) ∨ (d.1 < e.1 ∧ d.2 < e.2)

instance (M : Pairs) : Decidable (Chain M) := by unfold Chain; infer_instance

def rank (X : Finset ℕ) (i : ℕ) := (X.filter (· < i)).card

def pairUp (X Y : Finset ℕ) : Pairs :=
  (X ×ˢ Y).filter fun e => rank X e.1 = rank Y e.2

def diagrams (T : Finset ℕ) : Finset Pairs :=
  (((T.powerset ×ˢ T.powerset).image fun d => pairUp d.1 d.2).filter Chain)

variable {M : Pairs} {i j : ℕ} {T : Finset ℕ}

theorem rank_lt (hi : i ∈ T) (e : i < j) : rank T i < rank T j := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans e⟩
  intro sub
  exact (lt_irrefl i) (mem_filter.mp (sub (mem_filter.mpr ⟨hi,e⟩))).2

theorem rank_unique (hi : i ∈ T) (hj : j ∈ T) (eq : rank T i = rank T j) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact ((rank_lt hi l).ne eq).elim
  · exact e
  exact ((rank_lt hj l).ne eq.symm).elim

theorem Chain.fst (h : Chain M) : Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)) := by
  intro a ha b hb eq
  by_contra ne
  have := h a ha b hb ne
  omega

theorem Chain.snd (h : Chain M) : Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)) := by
  intro a ha b hb eq
  by_contra ne
  have := h a ha b hb ne
  omega

theorem rank_image {f : ℕ × ℕ → ℕ} (inj : Set.InjOn f (↑M : Set (ℕ × ℕ))) (k : ℕ) :
    rank (M.image f) k = (M.filter (fun d => f d < k)).card := by
  rw [rank,filter_image]
  exact card_image_iff.mpr (inj.mono (filter_subset ..))

theorem Chain.ranks (h : Chain M) {e} (he : e ∈ M) :
    rank (M.image Prod.fst) e.1 = rank (M.image Prod.snd) e.2 := by
  rw [rank_image h.fst,rank_image h.snd]
  congr 1
  apply filter_congr
  intro d hd
  by_cases eq : d = e
  · subst d
    simp
  have := h d hd e he eq
  omega

theorem Chain.rebuild (h : Chain M) :
    pairUp (M.image Prod.fst) (M.image Prod.snd) = M := by
  ext e
  rw [pairUp,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨a,b⟩,eq⟩
    obtain ⟨d,hd,ed⟩ := mem_image.mp a
    have r := h.ranks hd
    rw [ed] at r
    have snd := rank_unique (mem_image_of_mem Prod.snd hd) b (r.symm.trans eq)
    exact (Prod.ext ed snd : d = e) ▸ hd
  exact fun he => ⟨⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩,h.ranks he⟩

theorem Chain.mem (h : Chain M) (t : ∀ e ∈ M, e.1 ∈ T ∧ e.2 ∈ T) :
    M ∈ diagrams T := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(M.image Prod.fst,M.image Prod.snd),
    mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩,h.rebuild⟩,h⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (t _ he).1
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact (t _ he).2

theorem members (h : M ∈ diagrams T) {e} (he : e ∈ M) : e.1 ∈ T ∧ e.2 ∈ T := by
  obtain ⟨⟨X,Y⟩,s,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  obtain ⟨x,y⟩ := mem_product.mp s
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp he).1
  exact ⟨mem_powerset.mp x a,mem_powerset.mp y b⟩

theorem count (T : Finset ℕ) : (diagrams T).card ≤ 2^(2*T.card) := by
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  rw [card_product,card_powerset,two_mul,Nat.pow_add]

end TriAPX.Code
