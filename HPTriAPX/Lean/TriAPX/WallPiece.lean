module
public import TriAPX.WallReading

/-! Concatenate straight segments and longer wall walks. Record the
containing set, endpoints and duration, without unfolding the paths. -/
@[expose] public section
namespace TriAPX.Patch

structure Piece (p q : Site) (d : ℤ) (region : Site → Prop) where
  path : Route
  start : path.start = p
  finish : path.finish = q
  len : path.len = d
  sites : ∀ {z}, path.visits z → region z

namespace Piece
variable {p q r : Site} {d e : ℤ} {U V : Site → Prop}
  (A : Piece p q d U) (B : Piece q r e V)
  (h : ∀ z, U z → V z → z = q)

def reverse : Piece q p d U where
  path := A.path.reverse
  start := (Route.reverse_start _).trans A.finish
  finish := (Route.reverse_finish _).trans A.start
  len := A.len
  sites m := A.sites ((Route.reverse_visits _ _).mp m)

theorem meet (g : ∀ z, U z → V z → z = q) : A.path.Meets B.path where
  edge := A.finish.trans B.start.symm
  overlap z a b := (g z (A.sites a) (B.sites b)).trans A.finish.symm

def join (g : ∀ z, U z → V z → z = q) : Piece p r (d+e) (fun z => U z ∨ V z) where
  path := A.path.append B.path (A.meet B g)
  start := (Route.append_start ..).trans A.start
  finish := (Route.append_finish ..).trans B.finish
  len := congrArg₂ (· + ·) A.len B.len
  sites m := ((Route.append_visits ..).mp m).imp A.sites B.sites

theorem keep {s : ℤ} {z : Site} (m : A.path.Shows s z) : (A.join B h).path.Shows s z :=
  m.keep (A.meet B h)

theorem later {s : ℤ} {z : Site} (m : B.path.Shows s z) :
    (A.join B h).path.Shows (d+s) z := by
  have u := m.add (A.meet B h)
  rw [A.len] at u
  exact u

def label {x y : Site} {t : ℤ} (a : p = x) (b : q = y) (c : d = t) :
    Piece x y t U := ⟨A.path,A.start.trans a,A.finish.trans b,A.len.trans c,A.sites⟩

def vertical (x : ℤ) {y b : ℤ} (a : y ≤ b) :
    Piece (x,y) (x,b) (b-y) (fun z => z.1 = x ∧ y ≤ z.2 ∧ z.2 ≤ b) where
  path := Route.north x a
  start := (Route.northEnds x a).1
  finish := (Route.northEnds x a).2
  len := rfl
  sites m := Route.northSites x a m

def horizontal (y : ℤ) {x b : ℤ} (a : x ≤ b) :
    Piece (x,y) (b,y) (b-x) (fun z => x ≤ z.1 ∧ z.1 ≤ b ∧ z.2 = y) where
  path := (Across.flat y a).path
  start := (Across.flat y a).start
  finish := (Across.flat y a).finish
  len := rfl
  sites m := Across.flatSites a m

def diagonal (k : ℤ) {x b : ℤ} (a : x ≤ b) :
    Piece (x,x+k) (b,b+k) (b-x) (fun z => x ≤ z.1 ∧ z.1 ≤ b ∧ z.2 = z.1+k) where
  path := {
    len := b-x
    atTime t := (x+t,x+t+k)
    nonneg := sub_nonneg.mpr a
    step := by intros; simp [Adj,dirs]
    simple := by intros; simp_all }
  start := by simp [Route.start]
  finish := by simp [Route.finish]
  len := rfl
  sites m := by
    obtain ⟨i,l,h,rfl⟩ := m
    change i ≤ b-x at h
    exact ⟨by simp [l],by simp; omega,rfl⟩

end Piece
end TriAPX.Patch
