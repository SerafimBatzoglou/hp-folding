module

public import SquareFold.Slots

/-! Circular assignment of isolated sites to outgoing gaps.
Representatives A and B are stored in the same coordinates. For
the B arm, take predecessors in the reversed coordinates. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def predecessor (R : Finset ℤ) (z : ℤ) :=
  if h : (R.filter (· < z)).Nonempty then (R.filter (· < z)).max' h
  else if h : R.Nonempty then R.max' h else 0

theorem predecessor_mem {R : Finset ℤ} (h : R.Nonempty) (z : ℤ) :
    predecessor R z ∈ R := by
  unfold predecessor
  split
  · rename_i ha
    exact (Finset.mem_filter.mp (Finset.max'_mem _ ha)).1
  exact Finset.max'_mem _ h

theorem fiber_total {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (h : ∀ z ∈ s, f z ∈ t) :
    ∑ x ∈ t, (s.filter fun z => f z = x).card = s.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_eq_self.mpr h]

variable {w : Word} (rev : Bool) (s t : Finset (Idx w))

def armA := heads (X rev s)
def armB := reflect (-1) (heads (Y rev t))
def grid := armA rev s ×ˢ armB rev t

def ownerY (i : Idx w) := predecessor (armA rev s) (coord rev i)
def ownerX (i : Idx w) := -1 - predecessor (heads (Y rev t)) (-1-coord rev i)

def outY (x : ℤ) := ((isolated t s).filter fun i => ownerY rev s i = x).card
def outX (y : ℤ) := ((isolated s t).filter fun i => ownerX rev t i = y).card

def lengthsX := bins (armB rev t) (outX rev s t)
def lengthsY := bins (armA rev s) (outY rev s t)

theorem cardA : (armA rev s).card = units s := by rw [armA,card_heads,X_count]

theorem cardB : (armB rev t).card = units t := by
  rw [armB,reflect_card,card_heads,Y_count]

theorem totalY (pos : 0 < s.card) :
    (lengthsY rev s t).sum = (isolated t s).card := by
  rw [lengthsY,bins_sum]
  apply fiber_total _ _ (ownerY rev s)
  intro i _
  apply predecessor_mem
  rw [← Finset.card_pos,cardA]
  have := limits s
  omega

theorem totalX (pos : 0 < t.card) :
    (lengthsX rev s t).sum = (isolated s t).card := by
  rw [lengthsX,bins_sum]
  apply fiber_total _ _ (ownerX rev t)
  intro i _
  rw [armB,reflected,ownerX,show ∀ z : ℤ, -1-(-1-z)=z by intro z; omega]
  apply predecessor_mem
  rw [← Finset.card_pos,card_heads,Y_count]
  have := limits t
  omega

def massA (x : ℤ) := mass (X rev s) x
def massB (y : ℤ) := mass (Y rev t) (-1-y)

theorem sumA : ∑ x ∈ armA rev s, massA rev s x = s.card := by
  unfold armA massA
  rw [sum_mass,X_card]

theorem sumB : ∑ y ∈ armB rev t, massB rev t y = t.card := by
  rw [armB,reflect,Finset.sum_image]
  · simp only [massB,show ∀ z : ℤ, -1-(-1-z)=z by intro z; omega,sum_mass,Y_card]
  intro x _ y _ e
  dsimp at e
  omega

def price (z : ℤ × ℤ) := 2 + massA rev s z.1 * massB rev t z.2

theorem base_total : ∑ z ∈ grid rev s t, price rev s t z =
    2 * units s * units t + s.card * t.card := by
  unfold price grid
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_product,cardA,cardB,
      nsmul_eq_mul,Nat.cast_id,Finset.sum_product]
  simp only [← Finset.mul_sum,sumB,← Finset.sum_mul,sumA]
  ring

/-- Group the actual linear backbone edges by their two units. -/
def edgePair (e : Idx w × Idx w) :=
  (rep (X rev s) (coord rev e.1),-1-rep (Y rev t) (-1-coord rev e.2))

def touches (z : ℤ × ℤ) := ((edges s t).filter fun e => edgePair rev s t e = z).card

theorem edge_total : ∑ z ∈ grid rev s t, touches rev s t z = (edges s t).card := by
  apply fiber_total _ _ (edgePair rev s t)
  intro e h
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  rw [grid,edgePair,Finset.mem_product]
  constructor
  · exact rep_mem (Finset.mem_image.mpr ⟨_,hs,rfl⟩)
  rw [armB,reflected,show ∀ z : ℤ, -1-(-1-z)=z by intro z; omega]
  apply rep_mem
  rw [Y,reflected,show ∀ z : ℤ, -1-(-1-z)=z by intro z; omega]
  exact Finset.mem_image.mpr ⟨_,ht,rfl⟩

end SquareFold.Units
