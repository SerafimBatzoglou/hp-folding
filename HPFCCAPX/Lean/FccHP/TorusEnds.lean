module

public import FccHP.TorusGraph

/-! A vertex is present in at most six gadgets. In one gadget,
a direction and a choice of endpoint recover the down origin. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}
variable {k l r : Index n m}

def Bounded (M : Scheme n m) := ∀ d v, (Finset.univ.filter (fun i => M i d = v)).card ≤ 6

def owners (M : Scheme n m) (a : Node n m) :=
  Finset.univ.filter (fun i => tag M i a.1 = a)

theorem owners_bound (h : Bounded M) (a : Node n m) : (owners M a).card ≤ 6 := by
  rcases a with ⟨p,i|v⟩
  · have l : owners M (p,Sum.inl i) ⊆ {i} := by
      intro j e
      have a := (Finset.mem_filter.mp e).2
      by_cases s : shared p
      · simp [tag,s] at a
      · simpa [tag,s] using a
    exact (Finset.card_le_card l).trans (by simp)
  · refine le_trans ?_ (h (part p) v)
    apply Finset.card_le_card
    intro j e
    have a := (Finset.mem_filter.mp e).2
    by_cases s : shared p
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [tag,s] using a⟩
    · simp [tag,s] at a

def pick {A : Type} (e : A × A) (b : Bool) := if b then e.2 else e.1

def origin (p : Point) (s : Side) (b : Bool) : Point :=
  if b then
    if s = 0 then south p else if s = 1 then west p else south (west p)
  else
    if s = 0 then west p else if s = 1 then south (west p) else south p

theorem local_origin (p : Point) (s : Side) (b : Bool) :
    origin (pick (dart p s) b) s b = p := by
  cases b <;> fin_cases s <;>
    simp [origin,pick,dart,north,south,east,west,pred_succ]

theorem pick_arc (M : Scheme n m) (i : Fin m) (p : Point) (s : Side) (b : Bool) :
    pick (arc M i p s) b = tag M i (pick (dart p s) b) := by cases b <;> rfl

def potential (M : Scheme n m) (a : Node n m) (x : Fin m × Side × Bool) :=
  (arc M x.1 (origin a.1 x.2.1 x.2.2) x.2.1,x.2.2)

def candidates (M : Scheme n m) (a : Node n m) :=
  (owners M a ×ˢ Finset.univ).image (potential M a)

theorem potential_count (h : Bounded M) (a : Node n m) :
    (candidates M a).card ≤ 36 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_univ]
  have := owners_bound h a
  simp [Side]
  omega

theorem potential_mem {b : Bool} (e : Arc n m) (h : Link M e.1 e.2) (l : pick e b = a) :
    (e,b) ∈ candidates M a := by
  obtain ⟨i,p,s,_,eq⟩ := h
  change arc M i p s = e at eq
  subst e
  rw [pick_arc] at l
  subst a
  refine Finset.mem_image.mpr ⟨(i,s,b),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,Finset.mem_univ _⟩,?_⟩
  change (arc M i (origin (pick (dart p s) b) s b) s,b) = _
  rw [local_origin]

end FccHP.Torus
