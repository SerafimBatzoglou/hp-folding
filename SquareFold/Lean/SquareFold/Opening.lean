module

public import SquareFold.Nested

/-! The opening loss is controlled on every subproduct. Charge a
cut beginning at an A to that A. If it begins at a B, charge it
to the last B before that cut. Each charge is injective within
its own arm. -/
@[expose] public section
namespace SquareFold.Cuts

variable {A B : Finset ℤ} {x y c : ℤ}

theorem rank_inj (A B : Finset ℤ) : Set.InjOn (rank A B) (↑(A ∪ B) : Set ℤ) := by
  intro u hu v hv eq
  exact pos_inj (c := 0) hu hv (by rw [pos,pos,eq])

theorem rank_range (d : Disjoint A B) : (A ∪ B).image (rank A B) = cuts A B := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr (rank_bounds hz)
  rw [Finset.card_image_of_injOn (rank_inj _ _),cuts_card,Finset.card_union_of_disjoint d]

def opens (A B : Finset ℤ) (p : ℤ × ℤ) : Prop :=
  ∀ u ∈ A, pos A B (label A B p) p.1 ≤ pos A B (label A B p) u

instance (A B : Finset ℤ) (p : ℤ × ℤ) : Decidable (opens A B p) := by
  unfold opens
  infer_instance

theorem lastB (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) (op : opens A B (x,y)) :
    ∀ v ∈ B, pos A B (label A B (x,y)) v ≤ pos A B (label A B (x,y)) y := by
  intro v hv
  have h := fits d hx hy
  by_contra! lt
  obtain ⟨u,hu,e⟩ := coversY d h.valid hv (le_trans h.right.1 lt.le)
  have g := fits d hu hv
  rw [e] at g
  exact ((nested hu hx hv hy g h).mpr lt).not_ge (op u hu)

theorem startsB (d : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (op : opens A B (x,y)) (e : rank A B x ≠ label A B (x,y)) :
    ∃ z ∈ B, rank A B z = label A B (x,y) := by
  have h := (fits d hx hy).valid
  rw [← rank_range d] at h
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
  rcases Finset.mem_union.mp hz with ha|hb
  · have u := op z ha
    have v := (fits d hx hy).left.1
    have r : pos A B (label A B (x,y)) z = 0 := by simp [pos,eq]
    have same := pos_inj (Finset.mem_union_left B hx) (Finset.mem_union_left B ha)
      (c := label A B (x,y)) (le_antisymm u (r.symm ▸ v))
    exact (e (same.symm ▸ eq)).elim
  exact ⟨z,hb,eq⟩

theorem second_charge {u : ℤ} (d : Disjoint A B) (hx : x ∈ A) (hu : u ∈ A) (hy : y ∈ B)
    (op : opens A B (x,y)) (op' : opens A B (u,y))
    (e : rank A B x ≠ label A B (x,y)) (e' : rank A B u ≠ label A B (u,y)) :
    x = u := by
  obtain ⟨z,hz,a⟩ := startsB d hx hy op e
  obtain ⟨k,hk,b⟩ := startsB d hu hy op' e'
  have l := lastB d hx hy op k hk
  have r := lastB d hu hy op' z hz
  have h := fits d hx hy
  have g := fits d hu hy
  have eq : label A B (x,y) = label A B (u,y) := by
    have := rank_bounds (Finset.mem_union_right A hy)
    have := Finset.mem_Ico.mp h.valid
    have := Finset.mem_Ico.mp g.valid
    unfold pos at l r
    rw [b] at l
    rw [a] at r
    omega
  rw [eq] at h
  exact uniqueX hx hu h g

/-- No hypothesis about consecutive members of either subset. -/
theorem subproduct {S T : Finset ℤ} (d : Disjoint A B) (sa : S ⊆ A) (tb : T ⊆ B) :
    ((S ×ˢ T).filter (opens A B)).card ≤ S.card + T.card := by
  let F := (S ×ˢ T).filter (opens A B)
  let test := fun p : ℤ × ℤ => rank A B p.1 = label A B p
  have mem : ∀ p ∈ F, (p.1 ∈ S ∧ p.2 ∈ T) ∧ opens A B p := by
    intro p hp
    exact ⟨Finset.mem_product.mp (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  change F.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not test]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun p hp => (mem p (Finset.mem_filter.mp hp).1).1.1
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq e
    change x = u at e
    subst u
    obtain ⟨m,a⟩ := Finset.mem_filter.mp hp
    obtain ⟨n,b⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨hx,hy⟩,_⟩ := mem _ m
    obtain ⟨⟨_,hv⟩,_⟩ := mem _ n
    have h := fits d (sa hx) (tb hy)
    have g := fits d (sa hx) (tb hv)
    have l : label A B (x,y) = label A B (x,v) := Eq.trans (Eq.symm a) b
    rw [l] at h
    exact Prod.ext rfl (uniqueY (tb hy) (tb hv) h g)
  apply Finset.card_le_card_of_injOn Prod.snd
  · exact fun p hp => (mem p (Finset.mem_filter.mp hp).1).1.2
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq e
  change y = v at e
  subst v
  obtain ⟨m,a⟩ := Finset.mem_filter.mp hp
  obtain ⟨n,b⟩ := Finset.mem_filter.mp hq
  obtain ⟨⟨hx,hy⟩,op⟩ := mem _ m
  obtain ⟨⟨hu,_⟩,op'⟩ := mem _ n
  exact Prod.ext (second_charge d (sa hx) (sa hu) (tb hy) op op' a b) rfl

end SquareFold.Cuts
