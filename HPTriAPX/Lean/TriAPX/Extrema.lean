module
public import TriAPX.Damage

/-! A sharp component has minimum degree two. Each local supporting
direction at any site gives a *unique* global maximizer of that projection. -/
@[expose] public section
namespace TriAPX
open Finset

structure Sharp (X : Finset Site) : Prop where
  joined : Joined X
  size : 6 ≤ X.card
  sparse : Sparse X
  count : (inside X).card + 6 = 4 * X.card

variable {P : Ports} {X Y : Finset Site} {x y u : Site}

theorem Clean.sharp (c : Clean P Y X) (p : External P Y) : Sharp X := by
  have b := p.subset c.sub
  obtain ⟨i,h,_⟩ := c.counts p
  refine ⟨c.joined,?_,b.sparse,i⟩
  have k := card_biUnion_le (s := X) (t := P)
  rw [sum_const_nat b.count] at k
  omega

theorem insert_erase_bound (hx : x ∈ X) :
    (inside X).card ≤ (inside (X.erase x)).card + 2 * (link X x).card := by
  have h := inside_insert (X.erase x) x
  rw [insert_erase hx] at h
  have := card_le_card (link_mono (erase_subset x X) x)
  omega

theorem Sparse.bound (sp : Sparse X) (sz : 2 ≤ X.card) :
    (inside X).card + 6 ≤ 4 * X.card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : ∀ x ∈ X, 0 < (link X x).card
    · exact support_bound (card_pos.mp (by omega)) sp h
    obtain ⟨x,hn⟩ := not_forall.mp h
    obtain ⟨hx,hz⟩ := not_imp.mp hn
    have e := insert_erase_bound hx
    have a := card_erase_of_mem hx
    by_cases k : 2 ≤ (X.erase x).card
    · have := ih _ (erase_ssubset hx) (sp.subset (erase_subset ..)) k
      omega
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (X.erase x).card = 1 by omega)
    rw [hy,inside_singleton,card_empty] at e
    omega

theorem Sharp.min_degree (s : Sharp X) (hx : x ∈ X) : 2 ≤ (link X x).card := by
  have := s.size
  have := s.count
  have := card_erase_of_mem hx
  have := insert_erase_bound hx
  have := (s.sparse.subset (erase_subset x X)).bound (by omega)
  omega

theorem Sharp.local_le (s : Sharp X) (x : Site) (hx : x ∈ X) :
    (link X x).card + (supports (link X x)).card ≤ 4 :=
  (link_counts _ (mem_powerset.mpr (link_sub X x))
    (Nat.lt_of_lt_of_le (by decide) (s.min_degree hx)) (s.sparse x hx)).2

theorem Sharp.sums (s : Sharp X) :
    (∑ x ∈ X, ((link X x).card + (supports (link X x)).card)) = ∑ _ ∈ X, (4:ℕ) ∧
    (∑ x ∈ X, (supports (link X x)).card) = 6 := by
  have upper := sum_le_sum (g := fun _ => 4) s.local_le
  have lower := card_biUnion_le (s := X) (t := fun x => supports (link X x))
  rw [all_normals s.joined.ne,card_normals] at lower
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl)] at upper ⊢
  have := s.count
  have := inside_sum X
  omega

theorem Sharp.local_eq (s : Sharp X) (hx : x ∈ X) :
    (link X x).card + (supports (link X x)).card = 4 :=
  (sum_eq_sum_iff_of_le (g := fun _ => 4) s.local_le).mp s.sums.1 x hx

theorem Sharp.unique (s : Sharp X) (hx : x ∈ X) (hy : y ∈ X)
    (a : u ∈ supports (link X x)) (b : u ∈ supports (link X y)) : x = y := by
  by_contra ne
  let t := fun i => supports (link X i)
  let R := (X.erase x).biUnion t
  have positive : 0 < (t x ∩ R).card := card_pos.mpr
    ⟨u,mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨Ne.symm ne,hy⟩,b⟩⟩⟩
  have e : t x ∪ R = normals := by
    unfold R
    rw [← biUnion_insert, insert_erase hx]
    exact all_normals s.joined.ne
  have h := card_union_add_card_inter (t x) R
  rw [e,card_normals] at h
  have k : R.card ≤ ∑ i ∈ X.erase x, (t i).card := card_biUnion_le
  have v : (t x).card + ∑ i ∈ X.erase x, (t i).card = 6 :=
    (add_sum_erase X (fun i => (t i).card) hx).trans s.sums.2
  omega

theorem supported_of_max (h : u ∈ normals) (top : ∀ z ∈ X, proj u z ≤ proj u x) :
    u ∈ supports (link X x) := by
  refine mem_filter.mpr ⟨h,?_⟩
  intro d hd
  have := top _ (mem_link.mp hd).2
  rw [proj_add] at this
  omega

theorem Sharp.strict (s : Sharp X) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (a : u ∈ supports (link X x)) : proj u y < proj u x := by
  obtain ⟨z,hz,top⟩ := exists_max_image X (proj u) s.joined.ne
  have hn := (mem_filter.mp a).1
  obtain rfl := s.unique hx hz a (supported_of_max hn top)
  by_contra bad
  exact ne (s.unique hx hy a (supported_of_max hn
    (fun i hi => (top i hi).trans (le_of_not_gt bad))))

end TriAPX
