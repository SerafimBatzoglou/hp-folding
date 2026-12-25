module

public import SquareHP.FanBundle

/-! The two bends at the eastern approach and the western rise.
    All corner sites are exact intersections of offset lines. -/
@[expose] public section
namespace SquareHP.Draw

def fallLine (x y z : ℤ) : Regions := fun r => vert (x+r-2) z y

def westSouth (b x y z : ℤ) : Regions := fun r p =>
  horiz (x+r-2) b (y-((r:ℤ)-2)) p ∨ vert (x+r-2) z (y-((r:ℤ)-2)) p

def southWest (x a y h : ℤ) : Regions := fun r p =>
  vert (x+r-2) (h-((r:ℤ)-2)) y p ∨ horiz a (x+r-2) (h-((r:ℤ)-2)) p

def westRise (w v a h y : ℤ) : Regions := fun r p =>
  let e := (r:ℤ)-2
  (horiz (v-e) w (h-e) p ∨ vert (v-e) (h-e) (y-e) p) ∨ horiz a (v-e) (y-e) p

variable {a b x y z h w v : ℤ}

theorem fall_line (x : ℤ) (lo : z ≤ y) :
    Bundle (southPort x y) (southPort x z) (fun _ => (y-z).toNat) (fallLine x y z) := by
  refine ⟨fun r _ => (Run.upward (x+r-2) lo).reverse,?_⟩
  unfold fallLine vert
  intros; omega

theorem west_south (w : x+4 < b) (d : z+4 < y) :
    Bundle (westPort b y) (southPort x z)
      (fun r => (b-x+y-z-2*((r:ℤ)-2)).toNat) (westSouth b x y z) := by
  constructor
  · intro r i
    have l := (Run.eastward (y-((r:ℤ)-2)) (show x+r-2 ≤ b by omega)).reverse
    have k := (Run.upward (x+r-2) (show z ≤ y-((r:ℤ)-2) by omega)).reverse
    have t := l.connect k (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    rw [show (b-x+y-z-2*((r:ℤ)-2)).toNat =
      (b-(x+r-2)).toNat+(y-((r:ℤ)-2)-z).toNat by omega]
    exact t
  unfold westSouth horiz vert
  intros; omega

theorem south_west (w : a+4 < x) (d : h+4 < y) :
    Bundle (southPort x y) (westPort a h)
      (fun r => (x-a+y-h+2*((r:ℤ)-2)).toNat) (southWest x a y h) := by
  constructor
  · intro r i
    have k := (Run.upward (x+r-2) (show h-((r:ℤ)-2) ≤ y by omega)).reverse
    have l := (Run.eastward (h-((r:ℤ)-2)) (show a ≤ x+r-2 by omega)).reverse
    have t := k.connect l (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    rw [show (x-a+y-h+2*((r:ℤ)-2)).toNat =
      (y-(h-((r:ℤ)-2))).toNat+(x+r-2-a).toNat by omega]
    exact t
  unfold southWest horiz vert
  intros; omega

theorem west_rise (l : a+4 < v) (d : v+4 < w) (k : h+4 < y) :
    Bundle (westPort w h) (westPort a y) (fun _ => (w-a+y-h).toNat) (westRise w v a h y) := by
  constructor
  · intro r i
    let e := (r:ℤ)-2
    have u : -2 ≤ e ∧ e ≤ 2 := by unfold e; omega
    have b := (Run.eastward (h-e) (show v-e ≤ w by omega)).reverse
    have f := Run.upward (v-e) (show h-e ≤ y-e by omega)
    have t := (Run.eastward (y-e) (show a ≤ v-e by omega)).reverse
    have m := b.connect f (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    have n := m.connect t (by simp only [horiz,vert,Prod.ext_iff]; intros; omega)
    rw [show (w-a+y-h).toNat = (w-(v-e)).toNat+(y-e-(h-e)).toNat+(v-e-a).toNat by omega]
    exact n
  simp only [westRise,horiz,vert]
  intros; omega

end SquareHP.Draw
