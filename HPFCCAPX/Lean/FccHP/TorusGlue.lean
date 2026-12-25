module

public import FccHP.TorusPorts

/-! A shared vertex keeps its full torus coordinates, including
the position of its hole. Its extra label is the corresponding
element. Every other vertex records its private gadget ID. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
abbrev Scheme (n m : ℕ) := Fin m → Side → Fin n
abbrev Node (n m : ℕ) := Point × (Fin m ⊕ Fin n)
abbrev Arc (n m : ℕ) := Node n m × Node n m

variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}

def tag (M : Scheme n m) (i : Fin m) (x : Point) : Node n m :=
  (x,if shared x then .inr (M i (part x)) else .inl i)

def arc (M : Scheme n m) (i : Fin m) (q : Point) (s : Side) : Arc n m :=
  Prod.map (tag M i) (tag M i) (dart q s)

def Link (M : Scheme n m) (a b : Node n m) :=
  ∃ i q s, down q ∧ arc M i q s = (a,b)

theorem arc_proj (M : Scheme n m) (i : Fin m) (p : Point) (s : Side) :
    ((arc M i p s).1.1,(arc M i p s).2.1) = dart p s := rfl

theorem tag_inj (M : Scheme n m) (i : Fin m) : Function.Injective (tag M i) :=
  fun _ _ h => congrArg Prod.fst h

theorem tag_owner (h : tag M i x = tag M j y) (l : ¬shared x) : i = j := by
  have z : x = y := congrArg Prod.fst h
  subst y
  simpa [tag,l] using h

theorem tag_owner' (h : tag M i x = tag M j y) (l : ¬shared y) : i = j :=
  (tag_owner h.symm l).symm

theorem arc_coords (h : arc M i p s = arc M j q t) : p = q ∧ s = t := by
  apply dart_inj
  rw [← arc_proj M i,← arc_proj M j,h]

theorem arc_private (alive : down p) (inside : up (across p s))
    (h : arc M i p s = arc M j p s) : i = j := by
  by_cases a : shared (dart p s).1
  · have z : ¬ shared (dart p s).2 :=
      fun b => ((shared_iff alive s).mp ⟨a,b⟩).2 inside
    exact tag_owner (congrArg Prod.snd h) z
  exact tag_owner (congrArg Prod.fst h) a

theorem arc_shared (r : rim p s) :
    arc M i p s = arc M j p s ↔ M i (part (dart p s).1) = M j (part (dart p s).1) := by
  obtain ⟨l,u⟩ := (shared_iff r.1 s).mpr r
  simp [arc,Prod.ext_iff,tag,l,u,part_eq l u]

theorem Link.step (h : Link M a b) : Step a.1 b.1 := by
  obtain ⟨i,q,s,_,w⟩ := h
  rw [← show (arc M i q s).1 = a from congrArg Prod.fst w,
      ← show (arc M i q s).2 = b from congrArg Prod.snd w]
  exact dart_step q s

theorem Link.alive (h : Link M a b) (e : dart q s = (a.1,b.1)) : down q := by
  obtain ⟨i,r,t,k,w⟩ := h
  have same : dart r t = dart q s := by rw [← arc_proj M i,w,e]
  exact (dart_inj same).1 ▸ k

end FccHP.Torus
