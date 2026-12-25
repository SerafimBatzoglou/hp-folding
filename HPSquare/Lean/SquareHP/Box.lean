module

public import SquareHP.Exterior
public import Mathlib.Order.Interval.Finset.Nat

/-! Tight perimeter estimate by enlarging the bounding box one unit step
    at a time. The endpoint term cancels on returning to the origin. -/
@[expose] public section
namespace SquareHP

structure Box where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ

namespace Box

def Has (B : Box) (p : Site) :=
  B.x0 ≤ p.1 ∧ p.1 ≤ B.x1 ∧ B.y0 ≤ p.2 ∧ p.2 ≤ B.y1

def Inner (B : Box) (p : Site) :=
  B.x0 < p.1 ∧ p.1 < B.x1 ∧ B.y0 < p.2 ∧ p.2 < B.y1

def width (B : Box) := B.x1 - B.x0
def height (B : Box) := B.y1 - B.y0
def border (B : Box) := 2 * (B.width+B.height)

def grow (B : Box) (p : Site) : Box :=
  ⟨min B.x0 p.1, max B.x1 p.1, min B.y0 p.2, max B.y1 p.2⟩

def dist (o p : Site) := max (p.1-o.1) (o.1-p.1) + max (p.2-o.2) (o.2-p.2)

theorem keep (B : Box) {x : Site} (a : B.Has x) (y : Site) : (B.grow y).Has x := by
  unfold Has grow at *
  dsimp only
  omega

theorem add (B : Box) (y : Site) : (B.grow y).Has y := by
  simp [Has,grow]

theorem cost (B : Box) {o x y : Site} (a : B.Has o) (b : B.Has x) (step : Adj x y) :
    (B.grow y).border + dist o x ≤ B.border + 1 + dist o y := by
  unfold border width height grow dist
  dsimp only
  unfold Has at a b
  rcases unit_cases step with h|h|h|h <;> rw [h.1,h.2] <;> omega

end Box

/-- S records all visited sites. Repetitions are allowed. -/
inductive Travel : Site → Site → ℕ → Finset Site → Prop where
  | here (a : Site) : Travel a a 0 {a}
  | step {a b : Site} (e : Adj a b) : Travel a b 1 {a,b}
  | join {a b c : Site} {m n : ℕ} {S T : Finset Site}
      (p : Travel a b m S) (q : Travel b c n T) : Travel a c (m+n) (S ∪ T)

namespace Travel
variable {a b : Site} {n : ℕ} {S : Finset Site}

theorem reverse (p : Travel a b n S) : Travel b a n S := by
  induction p with
  | here => exact .here _
  | step e => rw [Finset.pair_comm]; exact .step (adj_symm e)
  | join _ _ x y => rw [Nat.add_comm,Finset.union_comm]; exact y.join x

theorem extend (p : Travel a b n S) {o : Site} (B : Box) (ho : B.Has o) (ha : B.Has a) :
    ∃ D : Box, (∀ x, B.Has x → D.Has x) ∧ D.Has b ∧ (∀ x ∈ S, D.Has x) ∧
      D.border + Box.dist o a ≤ B.border + n + Box.dist o b := by
  induction p generalizing B with
  | here => exact ⟨B,fun _ h => h,ha,by simpa,by simp⟩
  | @step a b e =>
    refine ⟨B.grow b,fun _ h => B.keep h _,B.add b,?_,B.cost ho ha e⟩
    intro x h
    rcases Finset.mem_insert.mp h with rfl|r
    · exact B.keep ha _
    · rw [Finset.mem_singleton.mp r]; exact B.add b
  | join p q first second =>
    obtain ⟨D,le,hb,hs,c⟩ := first B ho ha
    obtain ⟨E,ge,hc,ht,d⟩ := second D (le _ ho) hb
    refine ⟨E,fun _ h => ge _ (le _ h),hc,?_,by omega⟩
    intro x h
    exact (Finset.mem_union.mp h).elim (fun u => ge _ (hs x u)) (ht x)

theorem closed (p : Travel a a n S) :
    ∃ B : Box, (∀ x ∈ S, B.Has x) ∧ B.border ≤ n := by
  let A : Box := ⟨a.1,a.1,a.2,a.2⟩
  have h : A.Has a := by simp [A,Box.Has]
  obtain ⟨B,_,_,g,z⟩ := p.extend A h h
  have : A.border = 0 := by simp [Box.border,Box.width,Box.height,A]
  exact ⟨B,g,by omega⟩

theorem chain (v : ℕ → Site) (l h : ℕ) (le : l ≤ h)
    (steps : ∀ t, l ≤ t → t < h → Adj (v t) (v (t+1))) :
    Travel (v l) (v h) (h-l) ((Finset.Icc l h).image v) := by
  induction h, le using Nat.le_induction with
  | base => simpa using Travel.here (v l)
  | succ h hl ih =>
    have a := ih (fun t x y => steps t x (by omega))
    have b := a.join (Travel.step (steps h hl (by omega)))
    rw [show h-l+1 = h+1-l by omega] at b
    have e : (Finset.Icc l h).image v ∪ {v h,v (h+1)} = (Finset.Icc l (h+1)).image v := by
      ext x
      simp only [Finset.mem_union,Finset.mem_image,Finset.mem_Icc,Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨t,⟨i,j⟩,eq⟩|rfl|rfl)
        · exact ⟨t,by omega,eq⟩
        · exact ⟨h,by omega,rfl⟩
        · exact ⟨h+1,by omega,rfl⟩
      · rintro ⟨t,⟨i,j⟩,rfl⟩
        by_cases last : t = h+1
        · exact .inr (.inr (congrArg v last))
        · exact .inl ⟨t,by omega,rfl⟩
    rwa [e] at b

end Travel
end SquareHP
