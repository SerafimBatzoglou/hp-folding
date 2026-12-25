module
public import TriAPX.Route

/-! Route short joins underneath the slot line. The depth is exactly
the number of slot intervals, independent of the horizontal spacing. -/
@[expose] public section
namespace TriAPX

def detour (x y d i : ℤ) : Site :=
  if i ≤ d then (x,-i)
  else if i ≤ d+(y-x) then (x+(i-d),-d)
  else (y,i-(2*d+(y-x)))

def under (x y d : ℤ) (h : x < y) (a : 0 < d) : Route where
  len := 2*d+(y-x)
  atTime := detour x y d
  nonneg := by omega
  simple i l r j u v e := by
    unfold detour at e
    split_ifs at e <;> simp [Prod.mk.injEq] at e <;> omega
  step i l r := by
    unfold detour
    split_ifs <;> simp [Adj,dirs] <;> omega

theorem under_ends {x y d : ℤ} (h : x < y) (a : 0 < d) :
    (under x y d h a).start = (x,0) ∧ (under x y d h a).finish = (y,0) := by
  simp only [Route.start,Route.finish,under,detour]
  split_ifs <;> simp <;> omega

structure BelowLine (x y d : ℤ) (z : Site) : Prop where
  left : x ≤ z.1
  right : z.1 ≤ y
  bottom : -d ≤ z.2
  top : z.2 ≤ 0
  path : z.1 = x ∨ z.1 = y ∨ z.2 = -d

theorem under_sites {x y d : ℤ} {h : x < y} {a : 0 < d} {z : Site}
    (hz : (under x y d h a).visits z) : BelowLine x y d z := by
  obtain ⟨i,l,r,rfl⟩ := hz
  change i ≤ 2*d+(y-x) at r
  change BelowLine _ _ _ (detour x y d i)
  unfold detour
  split_ifs <;> constructor <;> simp <;> omega

namespace Slots
variable {k i j n : ℕ} {z : Site} {w : ℤ}

def axis (w : ℤ) (n : ℕ) := ((n : ℤ)-3)*w

theorem mono (pos : 0 < w) (lt : i < j) : axis w i < axis w j :=
  mul_lt_mul_of_pos_right (by omega) pos

def depth (k i : ℕ) := (hi k i : ℤ)-lo k i

theorem Short.deep (h : Short k i) : 0 < depth k i := by
  have := h.ends
  unfold depth
  omega

def Short.route (h : Short k i) (pos : 0 < w) :=
  under (axis w (lo k i)) (axis w (hi k i)) (depth k i) (mono pos h.ends.1) h.deep

theorem Short.free (h : Short k i) {pos : 0 < w} (r : reserved k n)
    (hz : (h.route pos).visits z) : z.1 ≠ axis w n := by
  obtain ⟨a,b,_⟩ := under_sites hz
  rcases h.clear r with u|u
  · exact (lt_of_lt_of_le (mono pos u) a).ne'
  exact (lt_of_le_of_lt b (mono pos u)).ne

theorem Short.separate (h : Short k i) (g : Short k j) (ne : i ≠ j) {pos : 0 < w}
    (hz : (h.route pos).visits z) (gz : (g.route pos).visits z) : False := by
  obtain ⟨a,b,c,_,m⟩ := under_sites hz
  obtain ⟨e,f,t,_,s⟩ := under_sites gz
  unfold depth at *
  rcases h.nest g ne with u|u|⟨u,v⟩|⟨u,v⟩
  · exact (mono pos u).not_ge (e.trans b)
  · exact (mono pos u).not_ge (a.trans f)
  · have := mono pos u
    have := mono pos v
    omega
  have := mono pos u
  have := mono pos v
  omega

end Slots
end TriAPX
