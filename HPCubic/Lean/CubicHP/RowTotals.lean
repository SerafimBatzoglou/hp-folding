module

public import CubicHP.TilePrices
public import CubicHP.Turns

/-! Each combination of parity, table and direction may use its own
tiling. Sum the price bounds on exactly the tiling that earned the price. -/
@[expose] public section
namespace CubicHP.Ratio.Bands

def total (large high : Bool) : List Tile → Offer
  | [] => ⟨0,0,0⟩
  | t :: ts =>
    let a := t.offer large high
    let b := total large high ts
    ⟨a.gain + b.gain, a.change + b.change, a.price + b.price⟩

theorem total_floor (l h : Bool) (ts : List Tile) :
    τ*(total l h ts).change ≤ (total l h ts).gain := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [total,mul_add]
    exact add_le_add (t.floor l h) ih

theorem total_covers {w b : ℚ} {l h : Bool}
    (each : ∀ t : Tile, Covers w b (t.offer l h)) (ts : List Tile) :
    Covers w b (total l h ts) := by
  induction ts with
  | nil => simp [Covers,total]
  | cons t ts ih =>
    have u := each t
    unfold Covers at *
    simp only [total,Nat.cast_add]
    linarith only [u,ih]

abbrev Tilings := Bool → Index → List Tile

def rows (a : Tilings) : Rows := fun i j => total j.1 j.2.1 (a i j)

theorem row_tables (a : Tilings) (i : Bool) : Tables (rows a i) where
  small _ lo hi _ :=
    ⟨total_covers (l := false) (h := true) (fun t => (t.small lo hi).1) _,
     total_covers (l := false) (h := false) (fun t => (t.small lo hi).2) _⟩
  middle _ lo hi _ :=
    ⟨total_covers (l := true) (h := true) (fun t => (t.middle lo hi).1) _,
     total_covers (l := true) (h := false) (fun t => (t.middle lo hi).2) _⟩
  last _ lo hi _ :=
    ⟨total_covers (l := true) (h := true) (fun t => (t.last lo hi).1) _,
     total_covers (l := true) (h := false) (fun t => (t.last lo hi).2) _⟩

/-- Conditions remaining for the physical circular construction, without
the signed multiplier or a choice of sign in the algorithm. -/
structure Circular (k c P : ℕ) (a : Tilings) : Prop where
  positive : ∀ i t, 0 < (rows a i t).markers k
  score : ∀ t u, 3*(k:ℚ)/2 + gainPair k (rows a false t) (rows a true u) ≤ c + 232
  graph : Graph P (rows a)

theorem Circular.physical {k c P : ℕ} {a : Tilings} (h : Circular k c P a) :
    Physical k c (rows a) :=
  ⟨fun i t => ⟨h.positive i t,total_floor _ _ _⟩,h.score⟩

theorem Circular.compare {k c P m d v : ℕ} {a : Tilings} (h : Circular k c P a)
    (charge : 3*k ≤ 3*d + P + 10*v + 2) (walk : 3*(k+d) + v ≤ 2*(m+2424)) :
    Comparison k m c :=
  Bands.compare h.physical (row_tables a) h.graph charge walk

end CubicHP.Ratio.Bands
