module

public import FccHP.GridClock

/-! Time t denotes marker 2t+d. A run records its exact occupied
lanes at every time in a half-open interval. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

abbrev Lanes := ℕ → ℤ → Prop

def Name (u : ℤ) (d t : ℕ) (v : ℤ) : Grid.Key := (2*(t:ℤ)+d,u,v)

def Region (u : ℤ) (d s e : ℕ) (P : Lanes) (i : Grid.Key) :=
  ∃ t v, s ≤ t ∧ t < e ∧ P t v ∧ i = Name u d t v

def enter (pos : 0 < bits) (u : ℤ) (d s : ℕ) (z : ℤ) :=
  (board pos).start (2*(s:ℤ)+d) u z
def leave (pos : 0 < bits) (u : ℤ) (d e : ℕ) (z : ℤ) :=
  (board pos).finish (2*(e:ℤ)+d-2) u z

def Run (pos : 0 < bits) (u : ℤ) (d s e : ℕ) (a b : ℤ)
    (xs : List (Tag (period bits))) (P : Lanes) :=
  ∃ I, (∀ i, i ∈ I ↔ Region u d s e P i) ∧
    (board pos).Traced I (enter pos u d s a) (leave pos u d e b) ((seven bits pos).strand xs)

variable {P Q R : Lanes}

def merge (t : ℕ) (P Q : Lanes) : Lanes := fun x v => if x < t then P x v else Q x v

theorem through_cut (pos : 0 < bits) (u : ℤ) (d t : ℕ) (z : ℤ) :
    Near (leave pos u d t z) (enter pos u d t z) := by
  have := (board pos).through (2*(t:ℤ)+d-2) u z
  rw [sub_add_cancel] at this
  exact this

theorem Run.change (run : Run pos u d s e a b xs P)
    (same : ∀ i, s ≤ i → i < e → ∀ z, P i z ↔ Q i z) : Run pos u d s e a b xs Q := by
  obtain ⟨I,h,p⟩ := run
  refine ⟨I,fun i => (h i).trans ?_,p⟩
  constructor <;> rintro ⟨j,z,l,r,y,eq⟩
  · exact ⟨j,z,l,r,(same j l r z).mp y,eq⟩
  · exact ⟨j,z,l,r,(same j l r z).mpr y,eq⟩

theorem Run.append (l : Run pos u d s t a b xs P) (r : Run pos u d t e b c ys Q) :
    Run pos u d s e a c (xs++ys) (merge t P Q) := by
  obtain ⟨I,h,p⟩ := l
  obtain ⟨J,g,q⟩ := r
  have lt : s < t := by
    obtain ⟨f,pin,occ,_⟩ := p
    have := pin.1
    have m : f.pos ⟨0,this⟩ ∈ (board pos).tiles I := occ ▸ Fold.mem_occupied.mpr ⟨_,rfl⟩
    obtain ⟨i,ii,_⟩ := Finset.mem_biUnion.mp m
    obtain ⟨_,_,_,_,_⟩ := (h i).mp ii
    omega
  have gt : t < e := by
    obtain ⟨f,pin,occ,_⟩ := q
    have := pin.1
    have m : f.pos ⟨0,this⟩ ∈ (board pos).tiles J := occ ▸ Fold.mem_occupied.mpr ⟨_,rfl⟩
    obtain ⟨i,ii,_⟩ := Finset.mem_biUnion.mp m
    obtain ⟨_,_,_,_,_⟩ := (g i).mp ii
    omega
  have sep : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro i m n
    obtain ⟨x,y,lx,hx,_,rfl⟩ := (h i).mp m
    obtain ⟨j,z,lj,hj,_,eq⟩ := (g _).mp n
    simp [Name] at eq
    omega
  refine ⟨I∪J,?_,by rw [strand_append]; exact p.join q sep (through_cut _ _ _ _ _)⟩
  intro i
  rw [Finset.mem_union,h,g]
  constructor
  · rintro (⟨j,z,l,r,y,eq⟩|⟨j,z,l,r,y,eq⟩)
    · exact ⟨j,z,l,by omega,by rw [merge,ite_eq_left r]; exact y,eq⟩
    · exact ⟨j,z,by omega,r,by rw [merge,ite_eq_right (by omega)]; exact y,eq⟩
  · rintro ⟨j,z,l,r,y,eq⟩
    unfold merge at y
    split at y
    · exact .inl ⟨j,z,l,by omega,y,eq⟩
    · exact .inr ⟨j,z,by omega,r,y,eq⟩

end FccHP.Stack
