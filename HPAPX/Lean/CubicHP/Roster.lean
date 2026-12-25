module

public import CubicHP.Catalog

/-! A global four-to-one count on the middle indices of the actual word.
    No fold, regularity or straightness assumption enters the count. -/
@[expose] public section
namespace CubicHP
namespace Spell
variable {g m k B : ℕ} {ss pre post : List Strand} {s : Strand} {l r : List ℕ}
  {i j : Idx (word g m ss)}

def roster (g m : ℕ) (ss : List Strand) (k : ℕ) :=
  Finset.univ.filter fun i : Idx (word g m ss) => i.val ∈ catalog g m k ss

abbrev leaves (g m : ℕ) (ss : List Strand) := roster g m ss 0
abbrev hubs (g m : ℕ) (ss : List Strand) := roster g m ss 1

theorem mem_roster : j ∈ roster g m ss k ↔ j.val ∈ catalog g m k ss := by simp [roster]

theorem roster_count (g m k : ℕ) (ss : List Strand) :
    (roster g m ss k).card = (ss.map (count k)).sum := by
  have eq : (roster g m ss k).image Fin.val = catalog g m k ss := by
    ext b
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact mem_roster.mp hi
    · intro h
      obtain ⟨_,_,_,_,_,a,_⟩ := mem_catalog.mp h
      obtain ⟨i,e,_⟩ := a.middle
      exact ⟨i,mem_roster.mpr (by rwa [e]),e⟩
  rw [← catalog_count g m,← eq,Finset.card_image_of_injective _ Fin.val_injective]

theorem middle_of_roster (a : j ∈ roster g m ss k) : Middle j := by
  obtain ⟨_,_,_,_,_,d,_⟩ := mem_catalog.mp (mem_roster.mp a)
  obtain ⟨i,e,p⟩ := d.middle
  exact Fin.ext e ▸ p

theorem Address.roster_iff (d : Address g m ss j.val pre s post l r) :
    j ∈ roster g m ss k ↔ s.white = false ∧ span l % 2 = k := by
  rw [mem_roster,mem_catalog]
  constructor
  · rintro ⟨_,_,_,_,_,a,p⟩
    obtain ⟨_,v,_,u,_⟩ := d.unique a
    rw [v,u]
    exact p
  · exact fun h => ⟨_,_,_,_,_,d,h⟩

theorem hub_iff {f : Fold (word g m ss)} (h : Roles B ss) (mid : Middle j) (a : Along i j) :
    j ∈ hubs g m ss ↔ Center f (f.pos i) := by
  obtain ⟨_,s,_,_,_,d⟩ := locate_middle mid
  have mem : s ∈ ss := by rw [d.strand]; simp
  rw [d.is_return h mid a,h.returns mem d.gates]
  exact d.roster_iff

theorem leaf_iff (h : Roles B ss) (mid : Middle j) (a : Along i j) :
    j ∈ leaves g m ss ↔ i.val % 2 = black ss := by
  obtain ⟨p,s,t,l,r,d⟩ := locate_middle mid
  have mem : s ∈ ss := by rw [d.strand]; simp
  have idx := d.index
  unfold Along at a
  rw [leaves,d.roster_iff]
  cases col : s.white with
  | false =>
    have b := h.origin d.strand col g m
    simp only [true_and]
    omega
  | true =>
    have pl : Plain l := by
      rcases h _ mem with ⟨v,_⟩|⟨v,_⟩|⟨_,v⟩
      · simp [col] at v
      · simp [col] at v
      · exact fun q hq => v q (by rw [d.gates]; exact List.mem_append_left _ hq)
    have even := pl.even
    have pr : ∀ u ∈ p, span u.gates % 2 = 0 :=
      fun _ hu => h.even _ (by rw [d.strand]; exact List.mem_append_left _ hu)
    have e := offset_parity g m p s pr
    have hd : ss.headD ⟨false,[]⟩ = p.headD s := by
      rw [d.strand]
      cases p <;> simp
    rw [black,hd]
    rw [col] at e
    cases hv : (p.headD s).white <;> rw [hv] at e <;> simp at e ⊢ <;> omega

end Spell
open Spell
variable {g M w : ℕ}

theorem Graph.roster_counts (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w) :
    (leaves g (K w*M) (G.strands name)).card = 4 * (g * (K w*M+1)) ∧
    (hubs g (K w*M) (G.strands name)).card = g * (K w*M+1) := by
  have a (s : Side) (x z : Name M w) := (data_count s x z).1
  have b (s : Side) (x z : Name M w) := (data_count s x z).2
  have u (x z : Name M w) := (supply_count x z pos).1
  have v (x z : Name M w) := (supply_count x z pos).2
  have empty (k : ℕ) : count k (idle M w) = 0 := rfl
  simp only [leaves,hubs,roster_count,strands,List.map_append,List.sum_append,List.map_ofFn,
    List.map_replicate,Function.comp_def,a,b,u,v,empty,List.ofFn_const,List.sum_replicate,
    nsmul_eq_mul,Nat.cast_id,mul_zero,add_zero,zero_add]
  rw [← Nat.mul_assoc g 2,Nat.mul_comm g 2,Nat.mul_assoc]
  exact ⟨by omega,trivial⟩

end CubicHP
