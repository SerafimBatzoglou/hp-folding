module

public import CubicHP.DoubleDock

/-! A local strip fits either embedding, including the displaced one.
The entire positive exit ray above its last vertex stays free. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

structure Zone (p : Site) : Prop where
  x : 0 ≤ X p
  y : -1 ≤ Y p
  sum : 0 ≤ X p + Y p
  lo : -1 ≤ X p - Y p
  hi : X p - Y p ≤ 2
  free : X p = 0 → Y p = 0 → Z p ≤ 1

def embed (dir m : Bool) (p : Site) : Site :=
  (-1-shift m - (if dir then X p else Y p),
    2-shift m + (if dir then Y p else X p),Z p - 1)

section
variable {p q : Site} {dir m : Bool}

theorem embed_inj (dir m : Bool) : Function.Injective (embed dir m) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  cases dir <;> simp [embed,X,Y,Z]
  omega

theorem embed_adj (dir m : Bool) (h : Adj p q) : Adj (embed dir m p) (embed dir m q) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  cases dir
  · have t := (show ∀ v ∈ dirs, (-v.2.1,v.1,v.2.2) ∈ dirs by decide) _ h
    have e : embed false m (u,v,w) - embed false m (x,y,z) = (-(v-y),u-x,w-z) := by
      simp [embed,X,Y,Z,Prod.mk_sub_mk]
    unfold Adj; rw [e]; exact t
  have t := (show ∀ v ∈ dirs, (-v.1,v.2.1,v.2.2) ∈ dirs by decide) _ h
  have e : embed true m (u,v,w) - embed true m (x,y,z) = (-(u-x),v-y,w-z) := by
    simp [embed,X,Y,Z,Prod.mk_sub_mk]
  unfold Adj; rw [e]; exact t

theorem embed_zero (dir m : Bool) : embed dir m (0,0,0) = dock m (-1) := by
  cases dir <;> simp [embed,dock,X,Y,Z]

theorem embed_last (dir m : Bool) : embed dir m (0,0,1) = dock m 0 := by
  cases dir <;> simp [embed,dock,X,Y,Z]

theorem Zone.outside (z : Zone p) (dir m : Bool) : Outside dir m true (embed dir m p) := by
  obtain ⟨a,b,c,d,e,_⟩ := z
  cases dir <;> cases m <;> constructor <;>
    simp [baseSum,embed,shift,X,Y,Z] at * <;> omega

theorem Zone.enter (z : Zone p) (dir m : Bool) (h : Approach q) :
    q ≠ embed dir m p := by
  rintro rfl
  have := z.sum
  cases dir <;> cases m <;> simp [Approach,embed,shift,X,Y] at * <;> omega

theorem Zone.leave (z : Zone p) (dir : Bool) (h : Return m q) :
    embed dir m p ≠ q := by
  rintro rfl
  have := z.sum
  have := z.free
  cases dir <;> cases m <;> simp [Return,embed,shift,X,Y,Z] at * <;> omega

end

structure Strip (f : Line) (e b : ℕ) : Prop extends Trail f e b where
  first : f e = (0,0,0)
  last : f b = (0,0,1)
  zone : ∀ i, e ≤ i → i ≤ b → Zone (f i)

def place (dir m : Bool) (e b d : ℕ) (f : Line) : Line :=
  join (join (enter m e) e (fun i => embed dir m (f i))) b (leave m b d)

variable {e b d i : ℕ} {f : Line}

structure Margins (e b d : ℕ) : Prop where
  room : 4 ≤ e
  parity : e%2 = 0
  exit : b+3 ≤ d
  odd : (d-b)%2 = 1

namespace Strip
variable (p : Strip f e b) (s : Margins e b d) (dir m : Bool)
include p s

theorem begins :
    Double.enter m e e = (fun i => embed dir m (f i)) e := by
  simp only [enter_end _ s.room,p.first,embed_zero]

theorem ends :
    join (Double.enter m e) e (fun i => embed dir m (f i)) b = Double.leave m b d b := by
  rw [joined (p.begins s dir m) p.bound,leave_start _ s.exit,p.last,embed_last]

theorem middle (l : e ≤ i) (r : i ≤ b) : place dir m e b d f i = embed dir m (f i) := by
  rw [place,join_left _ _ r,joined (p.begins s dir m) l]

theorem run : Weave.Run (place dir m e b d f) d := by
  have a := (enter_trail m s.room s.parity).glue
    (p.toTrail.map _ (embed_inj dir m) (embed_adj dir m)) (p.begins s dir m)
    (fun _ _ h _ l r => (p.zone _ l.le r).enter dir m (enter_zone m h))
  apply Trail.run
  apply a.glue (leave_trail m s.exit s.odd) (p.ends s dir m)
  intro i _ h j u _
  rcases lt_or_ge i e with l|l
  · rw [join_left _ _ l.le]
    exact distant (enter_zone m l) (leave_zone m u)
  rw [joined (p.begins s dir m) l]
  exact (p.zone i l h.le).leave dir (leave_zone m u)

theorem inside (l : i < d) :
    Home (place dir m e b d f i) ∨ Outside dir m true (place dir m e b d f i) := by
  rcases lt_or_ge i e with h|h
  · rw [place,join_left _ _ (h.le.trans p.bound),join_left _ _ h.le]
    exact enter_inside dir m h
  rcases le_or_gt i b with r|r
  · rw [p.middle s dir m h r]
    exact .inr ((p.zone _ h r).outside dir m)
  rw [place,join_right _ _ r]
  exact leave_inside dir m r l

theorem template {H : ℕ → Prop} {k : ℕ} (w : Wins (place dir m e b d f) d H k) :
    Template dir m true d H k (place dir m e b d f) := by
  refine ⟨p.run s dir m,?_,?_,fun _ h => p.inside s dir m h,w⟩
  · rw [place,join_left _ _ (Nat.zero_le _),join_left _ _ (Nat.zero_le _),enter_start]
  rw [place,join_right _ _ (by have := s.exit; omega),leave_end _ s.exit]

end Strip
end CubicHP.Ratio.Double
