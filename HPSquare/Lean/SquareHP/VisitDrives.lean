module

public import SquareHP.VisitTurns

/-! Insert a variable-length adjustment into each side of the marked
    section. Keep the edge counts outside that rectangle explicit. -/
@[expose] public section
namespace SquareHP.Draw

def arrival (b x y t u z : ℤ) (S : Regions) :=
  mergeSites (mergeSites (westSouth b x y t) S) (fallLine x u z)

def entry (x a z t u h : ℤ) (S : Regions) :=
  mergeSites (mergeSites (fallLine x z t) S) (southWest x a u h)

def arrivalCost (b x y t u z : ℤ) (r : ℕ) :=
  (b-x+y-t+(u-z)-2*((r:ℤ)-2)).toNat

def entryCost (x a z t u h : ℤ) (r : ℕ) :=
  (z-t+(u-h)+(x-a)+2*((r:ℤ)-2)).toNat

variable {a b x y z t u h d : ℤ} {n : Costs} {S : Regions}

theorem Fall.arrival_bundle (g : Fall x t u d n S) (w : x+4 < b)
    (hi : t+4 < y) (gap : u < t) (lo : z < u) :
    Bundle (westPort b y) (southPort x z) (fun r => arrivalCost b x y t u z r+n r)
      (arrival b x y t u z S) := by
  have l := west_south w hi
  have k := fall_line x lo.le
  have f : Touch (westSouth b x y t) S (southPort x t) := by
    apply g.trace.first_touch
    intro r i s j p b c
    have := g.box _ j _ c
    unfold westSouth horiz vert at b
    simp only [southPort,Prod.ext_iff]
    omega
  have m : Touch S (fallLine x u z) (southPort x u) := by
    apply g.trace.last_touch
    intro r i s j p b c
    have := g.box _ i _ b
    unfold fallLine vert at c
    simp only [southPort,Prod.ext_iff]
    omega
  have q : Apart (westSouth b x y t) (fallLine x u z) := by
    unfold Apart westSouth horiz fallLine vert
    intros; omega
  apply ((l.join g.trace f).join k (m.prepend q)).recost
  intro r i
  unfold arrivalCost
  omega

theorem Fall.entry_bundle (g : Fall x t u d n S) (w : a+4 < x)
    (hi : t < z) (gap : u < t) (lo : h+4 < u) :
    Bundle (southPort x z) (westPort a h) (fun r => entryCost x a z t u h r+n r)
      (entry x a z t u h S) := by
  have l := fall_line x hi.le
  have k := south_west w lo
  have f : Touch (fallLine x z t) S (southPort x t) := by
    apply g.trace.first_touch
    intro r i s j p b c
    have := g.box _ j _ c
    unfold fallLine vert at b
    simp only [southPort,Prod.ext_iff]
    omega
  have m : Touch S (southWest x a u h) (southPort x u) := by
    apply g.trace.last_touch
    intro r i s j p b c
    have := g.box _ i _ b
    unfold southWest horiz vert at c
    simp only [southPort,Prod.ext_iff]
    omega
  have q : Apart (fallLine x z t) (southWest x a u h) := by
    unfold Apart southWest horiz fallLine vert
    intros; omega
  apply ((l.join g.trace f).join k (m.prepend q)).recost
  intro r i
  unfold entryCost
  omega

end SquareHP.Draw
