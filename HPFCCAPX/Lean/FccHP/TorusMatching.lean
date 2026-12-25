module

public import FccHP.TorusDamage

/-! The decoder takes intact gadgets whose distinguished down face
is present. Selection of two occurrences of one element would
duplicate a rim edge. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}
variable {k' l' r' : Index n m} {c₀ : Selection (count n m)}
  {L : Finset (Fin m)} {A : Finset (Face n m)}

def Matching (M : Scheme n m) (L : Finset (Fin m)) :=
  ∀ d, Set.InjOn (fun i => M i d) ↑L

def Retain (M : Scheme n m) (A : Finset (Face n m)) (i : Fin m) :=
  i ∉ broken M A ∧ lower M i (0,2) ∈ A

instance retainDec (M : Scheme n m) (A : Finset (Face n m)) (i : Fin m) : Decidable (Retain M A i) :=
  inferInstanceAs (Decidable (i ∉ broken M A ∧ lower M i (0,2) ∈ A))

def extract (M : Scheme n m) (A : Finset (Face n m)) :=
  Finset.univ.filter (Retain M A)

def recover (M : Scheme n m) (c : Selection (count n m)) := extract M (chosen M c)

theorem extract_spec (P : Packed M A) (full : Full M) (ok : i ∉ broken M A) (a : down p) :
    i ∈ extract M A ↔ lower M i p ∈ A := by
  have t := (intact_sides.mpr (P.intact full ok)).constant
  rw [extract,Finset.mem_filter]
  exact ⟨fun h => (propagation t a).mpr h.2.2,
    fun h => ⟨Finset.mem_univ _,ok,(propagation t a).mp h⟩⟩

theorem intact_rim (P : Packed M A) (full : Full M) (d : Side)
    (a : i ∈ extract M A) :
    let w := slot d 0 false
    lower M i w.1 ∈ A ∧ outside m d (M i d) false 0 ∈ lower M i w.1 := by
  obtain ⟨_,l,_⟩ := Finset.mem_filter.mp a
  have t := (slot_facts d 0 false).1
  exact ⟨(extract_spec P full l t.1).mp a,by rw [outside_eq]; exact in_lower.mpr ⟨rfl,rfl⟩⟩

theorem extract_matching (P : Packed M A) (full : Full M) : Matching M (extract M A) := by
  intro d i a j b e
  obtain ⟨x,u⟩ := intact_rim P full d a
  obtain ⟨y,v⟩ := intact_rim P full d b
  change M i d = M j d at e
  rw [e] at u
  exact (lower_unique (slot_facts d 0 false).1.1 (P.unique x y u v)).1

theorem matching_bound (h : Matching M L) : L.card ≤ n := by
  rw [← Finset.card_image_of_injOn (h 0)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Matching.complete (h : Matching M L) (perfect : L.card = n) (d : Side) (v : Fin n) :
    ∃ i ∈ L, M i d = v := by
  let X := L.image (fun i => M i d)
  have eq : X = Finset.univ := Finset.eq_univ_of_card X
    ((Finset.card_image_of_injOn (h d)).trans (perfect.trans (Fintype.card_fin n).symm))
  exact Finset.mem_image.mp (show v ∈ X by rw [eq]; exact Finset.mem_univ _)

end FccHP.Torus
