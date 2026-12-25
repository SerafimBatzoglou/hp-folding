module

public import FccHP.ClausePerfect

/-! Missing first-part elements count the matching deficit exactly. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

variable {L : Finset (Fin (21*l))} {k : Fin l}

def key (F : Formula v l) (i : Fin (21*l)) := (pair l).symm (scheme F i 0)

def holes (F : Formula v l) (L : Finset (Fin (21*l))) :=
  Finset.univ \ L.image (key F)

theorem hole_count (h : Torus.Matching (scheme F) L) :
    (holes F L).card = 6*l-L.card := by
  have inj : Set.InjOn (key F) ↑L :=
    fun _ u _ w e => h 0 u w ((pair l).symm.injective e)
  rw [holes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injOn inj,
    Finset.card_univ,Fintype.card_congr (pair l),Fintype.card_fin]

theorem occupied {u : Pair l} (h : u ∉ holes F L) : ∃ i ∈ L, scheme F i 0 = pair l u := by
  have m : u ∈ L.image (key F) := by simpa [holes] using h
  obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp m
  exact ⟨i,t,by simp [key]⟩

theorem has_choice (h : Sum.inl x ∉ holes F L) : ∃ b, choice x b ∈ L := by
  obtain ⟨i,t,e⟩ := occupied h
  rcases as_var (.inl rfl) e with rfl | ⟨y,rfl,rfl⟩
  · exact ⟨true,t⟩
  exact ⟨false,t⟩

theorem has_special (h : Sum.inr (k,0) ∉ holes F L) : ∃ d, special (k,d) ∈ L := by
  obtain ⟨i,t,e⟩ := occupied h
  rcases as_private (.inl rfl) e with ⟨⟨j,d⟩,rfl,b⟩ | ⟨y,r,c,rfl,b⟩
  · obtain rfl : j = k := congrArg Prod.fst b
    exact ⟨d,t⟩
  exact absurd (congrArg Prod.snd b) (slot_ne_zero r)

end FccHP.Clause
