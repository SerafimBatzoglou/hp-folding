module

public import CubicHP.LocalRegion

/-! The adjustable edges of UNIT_GAP, FIVE and OCTET.
The inner strand follows the minus staircase except at its tip. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

inductive Shape where
  | dot | drop | plus | minus | inner
  deriving DecidableEq

structure Ray where
  base : Site
  shape : Shape

def Ray.point (r : Ray) (h j : ℕ) : Site :=
  let p := r.base
  let up : Site := (X p - (j/2 : ℕ),Y p + ((j+1)/2 : ℕ), Z p)
  let dn : Site := (X p - ((j+1)/2 : ℕ),Y p + (j/2 : ℕ), Z p)
  match r.shape with
  | .dot => p
  | .drop => (X p,Y p,Z p - j)
  | .plus => up
  | .minus => dn
  | .inner => if j = h then up else dn

/-- A box in sum, difference and height. Difference can be unbounded
above and height can be unbounded below. -/
structure Box where
  lo : ℤ
  hi : ℤ
  d : ℤ
  forward : Bool
  z : ℤ
  lower : Bool

def Box.Has (b : Box) (p : Site) :=
  b.lo ≤ X p + Y p ∧ X p + Y p ≤ b.hi ∧
  b.d ≤ Y p - X p ∧ (b.forward ∨ Y p - X p = b.d) ∧
  Z p ≤ b.z ∧ (b.lower ∨ Z p = b.z)

def Box.apart (a b : Box) : Bool :=
  a.hi < b.lo || b.hi < a.lo ||
  (!a.forward && a.d < b.d) || (!b.forward && b.d < a.d) ||
  (!a.lower && b.z < a.z) || (!b.lower && a.z < b.z)

theorem Box.ne {a b : Box} (sep : a.apart b) {p q : Site}
    (s : a.Has p) (t : b.Has q) : p ≠ q := by
  rintro rfl
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at sep
  unfold Has at s t
  rcases sep with ((((u|u)|⟨u,v⟩)|⟨u,v⟩)|⟨u,v⟩)|⟨u,v⟩ <;>
    first | omega | simp [u] at s t; omega

/-- Offset 0 includes the root. Offset 1 excludes it at the returning
end of each edge so that consecutive edges may share a vertex. -/
def Ray.box (r : Ray) (off : ℕ) : Box :=
  let p := r.base
  let s := X p + Y p
  let d := Y p - X p
  let z := Z p
  match r.shape with
  | .dot => ⟨s,s,d,false,z,false⟩
  | .drop => ⟨s,s,d,false,z-off,true⟩
  | .plus => ⟨s,s+1,d+off,true,z,false⟩
  | .minus => ⟨s-1,s,d+off,true,z,false⟩
  | .inner => ⟨s-1,s+1,d+off,true,z,false⟩

def Ray.safe (r : Ray) : Bool :=
  let p := r.base
  let b := r.box 0
  Z p ≤ 0 && ((X p = 0 && (Y p = 0 || Y p = 1) && !b.forward) ||
    (X p + 2 ≤ Y p && X p ≤ 0 && 1 ≤ Y p && 0 ≤ b.lo && b.hi ≤ 3))

namespace Ray
variable {r : Ray} {h i j off : ℕ}

theorem root (r : Ray) (h : ℕ) : r.point h 0 = r.base := by
  obtain ⟨p,t⟩ := r
  cases t <;> simp [point,X,Y,Z]

theorem boxed (r : Ray) (h : ℕ) (u : off ≤ j) : (r.box off).Has (r.point h j) := by
  obtain ⟨p,t⟩ := r
  cases t <;> simp [point,box,Box.Has,X,Y,Z] <;> (try split_ifs) <;>
    (try simp) <;> omega

theorem inside (s : r.safe) (h j : ℕ) :
    Home (r.point h j) ∨ Outside false false false (r.point h j) := by
  have b := r.boxed h (Nat.zero_le j)
  have c : X (r.point h j) ≤ X r.base ∧ Y r.base ≤ Y (r.point h j) := by
    obtain ⟨p,t⟩ := r
    cases t <;> simp [point,X,Y] <;> (try split) <;> (try simp) <;> omega
  have dz : (r.box 0).z = Z r.base ∧ (r.box 0).d = Y r.base - X r.base := by
    obtain ⟨p,t⟩ := r
    cases t <;> simp [box]
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at s
  unfold Box.Has at b
  rcases s with ⟨z,⟨⟨a,y⟩,f⟩|e⟩
  · left
    have eq : X (r.point h j) = X r.base ∧ Y (r.point h j) = Y r.base := by
      obtain ⟨p,t⟩ := r
      cases t <;> simp [box,point,X,Y] at f ⊢
    unfold Home
    omega
  right
  constructor <;> (try simp [baseSum]) <;> omega

theorem unique (bound : r.shape = .dot → h = 0) (a : i ≤ h) (b : j ≤ h)
    (e : r.point h i = r.point h j) : i = j := by
  obtain ⟨p,t⟩ := r
  cases t <;> simp [point] at e bound <;> (try split_ifs at e) <;>
    (try simp only [Prod.mk.injEq] at e) <;> omega

theorem step (bound : r.shape = .dot → h = 0) (a : j < h) :
    Adj (r.point h j) (r.point h (j+1)) := by
  obtain ⟨p,t⟩ := r
  cases t
  · exact False.elim (by have := bound rfl; omega)
  all_goals
    simp only [point]
    try split_ifs <;> try omega
  all_goals simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

end Ray
end CubicHP.Ratio.Elastic
