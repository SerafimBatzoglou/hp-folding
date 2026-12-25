module

public import FccHP.Location

/-! Segment counting at a marker. At most two incident H endpoints
can be outside the two mandatory rows, independently of segment length. -/
@[expose] public section
namespace FccHP.Fold.Rising

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z L U : ℤ} (a : f.Rising x d v p q N k l u)

def centers (f : Fold w) (x d v p : Site) (l : ℤ → ℤ) (z L U : ℤ) :=
  Finset.univ.filter fun i => f.pos i ∈ (Finset.Icc L U).image (middle x d v p l z)

theorem centers_mem {i : Idx w} :
    i ∈ centers f x d v p l z L U ↔ ∃ j ∈ Finset.Icc L U, f.pos i = middle x d v p l z j := by
  simp only [centers,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,eq_comm]

include a in
theorem center_point (mz : Deep N z) (h : Marker l u z) {j : ℤ} (mj : Small N j) :
    f.Interior (middle x d v p l z j) ∧ middle x d v p l z j ∈ box (3*N+4) x := by
  have sz : Small N z := by unfold Deep at mz; unfold Small; omega
  have b := a.slab.low.control (by have := a.slab.low0; unfold Small; omega) sz
  have c := a.slab.high.control (by rw [a.slab.high0]; unfold Small; decide) sz
  unfold Marker at h
  exact ⟨(a.slab.columns z j sz mj).inner _ (by omega) (by omega),
    box_mono (a.slab.frame.grid_box x sz mj (by unfold Small at *; omega)) (by omega)⟩

include a in
theorem segment_size (mz : Deep N z) (h : Marker l u z)
    (pad : -(N : ℤ)+1 < L ∧ U < (N : ℤ)-1) :
    ((centers f x d v p l z L U).biUnion bonded).card = (Finset.Icc L U).card*2 := by
  have m (j : ℤ) (hj : j ∈ Finset.Icc L U) : Small N j := by
    rw [Finset.mem_Icc] at hj
    unfold Small
    omega
  have inj : Set.InjOn (middle x d v p l z) (Finset.Icc L U) :=
    fun _ _ _ _ e => (a.slab.frame.grid_eq e).2.1
  have occ (j : ℤ) (hj : j ∈ Finset.Icc L U) : ∃ i, f.pos i = middle x d v p l z j := by
    obtain ⟨i,_,g⟩ := Finset.mem_image.mp (a.center_point mz h (m _ hj)).1.1
    exact ⟨i,g⟩
  have eq : (centers f x d v p l z L U).image f.pos = (Finset.Icc L U).image (middle x d v p l z) := by
    ext t
    constructor
    · intro e
      obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp e
      exact (Finset.mem_filter.mp g).2
    · intro e
      obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp e
      obtain ⟨i,v'⟩ := occ _ g
      exact Finset.mem_image.mpr ⟨i,centers_mem.mpr ⟨j,g,v'⟩,v'⟩
  have card := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ f.unique, Finset.card_image_of_injOn inj] at card
  rw [arms_count (k := k),card]
  intro i e
  obtain ⟨j,g,v'⟩ := centers_mem.mp e
  have info := a.center_point mz h (m j g)
  rw [← v'] at info
  exact ⟨info.1.center,a.good _ info.2⟩

/-- All H endpoints attached to the selected segment, as physical sites. -/
def incident (f : Fold w) (x d v p : Site) (l : ℤ → ℤ) (z L U : ℤ) :=
  ((centers f x d v p l z L U).biUnion bonded).image f.pos

/-- Omit the two edge positions that could be attached outside the segment. -/
def mandatory (a : f.Rising x d v p q N k l u) (z L U : ℤ) :=
  (Finset.Ico L U).image (a.slab.top.base (z+1)) ∪
    (Finset.Ioc L U).image (a.slab.bottom.base (z-1))

theorem mandatory_size (z L U : ℤ) :
    (a.mandatory z L U).card = 2*(U-L).toNat := by
  have disj : Disjoint ((Finset.Ico L U).image (a.slab.top.base (z+1)))
      ((Finset.Ioc L U).image (a.slab.bottom.base (z-1))) := by
    apply Finset.disjoint_left.mpr
    intro y h m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,g⟩ := Finset.mem_image.mp m
    rw [Slab.top_base,Slab.bottom_base] at g
    have k' := (a.slab.frame.grid_eq g).1
    omega
  have t (b : f.Panel N) (r : ℤ) : Function.Injective (b.base r) :=
    fun _ _ e => (b.frame.grid_eq e).2.1
  rw [mandatory,Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injective _ (t _ _),Finset.card_image_of_injective _ (t _ _),
    Int.card_Ico,Int.card_Ioc,two_mul]

theorem mandatory_in (mz : -(N : ℤ)+5 < z ∧ z < (N : ℤ)-5) (h : Marker l u z)
    (pad : -(N : ℤ)+1 < L ∧ U < (N : ℤ)-1) :
    a.mandatory z L U ⊆ incident f x d v p l z L U := by
  have member (y : Site) (r : ℤ) (g : L ≤ r ∧ r ≤ U)
      (t : Tether f y (middle x d v p l z r)) : y ∈ incident f x d v p l z L U := by
    obtain ⟨i,b,e,l',k'⟩ := t
    exact Finset.mem_image.mpr ⟨i,Finset.mem_biUnion.mpr
      ⟨b,centers_mem.mpr ⟨r,Finset.mem_Icc.mpr g,l'⟩,k'⟩,e⟩
  intro y m
  rcases Finset.mem_union.mp m with b|b
  · obtain ⟨j,s,rfl⟩ := Finset.mem_image.mp b
    rw [Finset.mem_Ico] at s
    obtain ⟨r,w',t⟩ := a.top_two (j := j) mz h (by omega)
    exact member _ r (by omega) t
  · obtain ⟨j,s,rfl⟩ := Finset.mem_image.mp b
    rw [Finset.mem_Ioc] at s
    obtain ⟨r,w',t⟩ := a.bottom_two (j := j) mz h (by omega)
    exact member _ r (by omega) t

theorem segment (mz : -(N : ℤ)+5 < z ∧ z < (N : ℤ)-5) (h : Marker l u z)
    (pad : -(N : ℤ)+1 < L ∧ U < (N : ℤ)-1) (ord : L ≤ U) :
    (incident f x d v p l z L U \ a.mandatory z L U).card = 2 := by
  have card : (incident f x d v p l z L U).card = (Finset.Icc L U).card * 2 := by
    rw [incident,Finset.card_image_of_injective _ f.unique]
    exact a.segment_size (by unfold Deep; omega) h pad
  have total := Finset.card_sdiff_add_card_eq_card (a.mandatory_in mz h pad)
  rw [card,a.mandatory_size,Int.card_Icc] at total
  omega

end FccHP.Fold.Rising
