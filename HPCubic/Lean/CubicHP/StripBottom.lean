module

public import CubicHP.StripSide

/-! The odd C₀–B₀ link is either one unit step or a detour below
the tracks. Its interior has no point in either track or outer tip. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def bottom (a b i : ℕ) : Site :=
  if i = a then (1,0,1)
  else if i < b ∧ 2*i ≤ a+b+1 then (1,-1,(a:ℤ)+2-i)
  else (1,0,(i:ℤ)-b)

structure OddLink (a b : ℕ) : Prop where
  before : a < b
  odd : (b-a)%2 = 1

variable {a b i : ℕ}

theorem bottom_start (a b : ℕ) : bottom a b a = (1,0,1) := ite_eq_left rfl

theorem bottom_end (l : a < b) : bottom a b b = (1,0,0) := by simp [bottom,l.ne']

theorem bottom_separate {p : Site} (l : a < i) (r : i < b) (x : Main p) : bottom a b i ≠ p := by
  rintro rfl
  obtain ⟨_,y,z⟩ := x
  rw [bottom,ite_eq_right l.ne'] at y z
  split_ifs at y z <;> simp [X,Y,Z] at y z
  omega

theorem bottom_zone (a b i : ℕ) : Zone (bottom a b i) := by
  unfold bottom
  split_ifs <;> constructor <;> simp [X,Y,Z]

theorem OddLink.trail (p : OddLink a b) : Trail (bottom a b) a b := by
  obtain ⟨l,r⟩ := p
  refine ⟨l.le,?_,?_⟩
  · intro i h u j k v e
    unfold bottom at e
    split_ifs at e <;> first | omega | simp at e
    all_goals omega
  intro i h u
  unfold bottom
  split_ifs <;> try omega
  all_goals simp [Adj,dirs,Prod.mk_sub_mk]
  all_goals omega

structure Tips (h : ℕ) (u v : Clock) (x y : Line) : Prop where
  ac : Turn h false u h x
  bd : Turn h true v (h+2) y
  disjoint : ∀ i, u (last h false) < i → i < u (h-last h true) →
    ∀ j, v (last h true) < j → j < v (h+2-last h false) → x i ≠ y j

variable {u v : Clock} {h j : ℕ} {x y : Line} {H : ℕ → Prop}

def left (h : ℕ) (u : Clock) (x : Line) := side h false u h x
def right (h : ℕ) (v : Clock) (y : Line) := side h true v (h+2) y

def strip (h : ℕ) (u v : Clock) (x y : Line) : Line :=
  join (join (left h u x) (u h) (bottom (u h) (v 0))) (v 0) (right h v y)

namespace Tips
variable (w : Tips h u v x y) (p : Series H h u v)
include w p

theorem first : Ready h false u h x :=
  ⟨p.height,le_rfl,p.primary,w.ac⟩

theorem second : Ready h true v (h+2) y :=
  ⟨p.height,by omega,p.secondary,w.bd⟩

theorem exclusive (i j : ℕ) : left h u x i ≠ right h v y j := by
  have a := w.first p
  have b := w.second p
  unfold left right
  intro eq
  rcases a.classify i with l|l|⟨l,r,e,t⟩ <;>
    rcases b.classify j with k|k|⟨k,s,g,q⟩
  all_goals first
    | have := (eq ▸ l : Lane _ _ _ (side h true v (h+2) y j)).unique k
      simp at this
    | exact q.ne p.height l eq.symm
    | exact t.ne p.height k eq
    | exact w.disjoint i l r j k s (e.symm.trans (eq.trans g))

omit w in
theorem link : OddLink (u h) (v 0) := by
  have := p.sep
  have := (p.early h le_rfl).1
  have := (p.late 0 (Nat.zero_le _)).1
  exact ⟨by omega,by omega⟩

theorem toLink : left h u x (u h) = bottom (u h) (v 0) (u h) :=
  ((w.first p).reverse (Nat.zero_le _)).trans (bottom_start _ _).symm

theorem fromLink :
    join (left h u x) (u h) (bottom (u h) (v 0)) (v 0) = right h v y (v 0) := by
  rw [join_right _ _ p.sep,bottom_end p.sep]
  exact ((w.second p).forward (Nat.zero_le _)).symm

omit w in
theorem atLeft (l : i ≤ u h) : strip h u v x y i = left h u x i := by
  rw [strip,join_left _ _ (l.trans p.sep.le),join_left _ _ l]

theorem atRight (l : v 0 ≤ i) : strip h u v x y i = right h v y i :=
  joined (w.fromLink p) l

theorem simple : Trail (strip h u v x y) (u 0) (v (h+2)) := by
  have a := w.first p
  have b := w.second p
  have first : Trail (left h u x) (u 0) (u h) := a.trail
  have q := first.glue (link p).trail (w.toLink p) (by
    intro i _ _ j l r
    rcases r.eq_or_lt with rfl|r
    · rw [bottom_end p.sep,show (1,0,0) = right h v y (v 0) from
        (b.forward (Nat.zero_le _)).symm]
      exact w.exclusive p _ _
    exact (bottom_separate l r (a.main i)).symm)
  apply q.glue b.trail (w.fromLink p)
  intro i _ r j _ _
  rcases le_or_gt i (u h) with l|l
  · rw [join_left _ _ l]
    exact w.exclusive p i j
  rw [join_right _ _ l]
  exact bottom_separate l r (b.main j)

theorem geometry : Strip (strip h u v x y) (u 0) (v (h+2)) := by
  have a := w.first p
  have b := w.second p
  refine ⟨w.simple p,?_,?_,?_⟩
  · rw [atLeft p (p.primary.mono (Nat.zero_le _) le_rfl)]
    exact a.forward (Nat.zero_le _)
  · rw [w.atRight p (p.secondary.mono (Nat.zero_le _) le_rfl)]
    exact b.reverse (Nat.zero_le _)
  intro i _ _
  unfold strip
  simp only [join]
  split_ifs
  · exact (a.main _).1
  · exact bottom_zone ..
  exact (b.main _).1

end Tips
end CubicHP.Ratio.Double
