module

public import CubicHP.CalendarDone

/-! No marker of the same color is skipped between consecutive
positions of one track, even when the track crosses the cut in dates. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
noncomputable section

theorem circular_neighbors {n s p q r : ℕ} (u : s < n) (v : p < n) (w : q < n) (z : r < n)
    (e : dist n s p < dist n s q)
    (h : ¬ (dist n s p < dist n s r ∧ dist n s r < dist n s q)) :
    (p < r → p < q ∧ q ≤ r) ∧ (r < q → p < q ∧ r ≤ p) := by
  unfold dist at e h
  split_ifs at e h <;> omega

namespace Schedule.OK
variable {c : Schedule} {o : Bool} {a b j : ℕ}

theorem consecutive (g : c.OK) (l : a+1 = b) (h : b < c.len)
    (u : j < c.s.size) (z : c.s.color j = o) :
    (c.atRank o a < j → c.atRank o a < c.atRank o b ∧ c.atRank o b ≤ j) ∧
    (j < c.atRank o b → c.atRank o a < c.atRank o b ∧ j ≤ c.atRank o a) := by
  have t : a < b := by omega
  obtain ⟨x,ex,ix⟩ := g.choice o (t.trans h)
  obtain ⟨y,ey,iy⟩ := g.choice o h
  apply circular_neighbors g.bound (rotate_bound g.bound x) (rotate_bound g.bound y) u
  · rw [unrotate g.bound x,unrotate g.bound y]
    exact g.selected_lt o t h
  rw [unrotate g.bound x,unrotate g.bound y]
  rintro ⟨m,n⟩
  have v : c.eligible o (dist c.s.size c.cut j) := by
    rw [eligible,rotate_dist g.bound u]
    refine ⟨z,?_⟩
    have := ex.2
    have := ey.2
    cases o <;> simp at * <;> omega
  have := tally.before m ex
  have := tally.before n v
  omega

end Schedule.OK

namespace Scene

def posAt (c : Scene) (o b : Bool) (i : ℕ) := c.pin o (c.along o b i)

variable {c : Scene} {w : Word} {i j : ℕ} {o b : Bool}

theorem next_offset (c : Scene) (o b : Bool) (l : i+1 < c.n) :
    if c.rev o then c.offset (c.along o b (i+1))+1 = c.offset (c.along o b i)
    else c.offset (c.along o b i)+1 = c.offset (c.along o b (i+1)) := by
  cases b <;> cases r : c.rev o <;>
    simp [Schedule.offset,along,read,base,r] <;> (try split_ifs) <;> omega

namespace OK
variable (g : c.OK w)
include g

theorem position (o b : Bool) (l : i < c.n) :
    c.posAt o b i < c.s.size ∧ c.s.color (c.posAt o b i) = o :=
  ⟨g.toOK.pin_lt _ (c.along_lt o b l),g.toOK.pin_color _ (c.along_lt o b l)⟩

theorem nearest (b : Bool) (l : i+1 < c.n) (u : j < c.s.size) (z : c.s.color j = o) :
    if c.rev o then
      j < c.posAt o b i → c.posAt o b (i+1) < c.posAt o b i ∧ j ≤ c.posAt o b (i+1)
    else
      c.posAt o b i < j → c.posAt o b i < c.posAt o b (i+1) ∧ c.posAt o b (i+1) ≤ j := by
  have e := c.next_offset o b l
  split at e <;> rename_i q
  · rw [ite_eq_left q]
    exact (g.toOK.consecutive e
      (Schedule.offset_bound (c.along_lt o b (by omega))) u z).2
  rw [ite_eq_right q]
  exact (g.toOK.consecutive e (Schedule.offset_bound (c.along_lt o b l)) u z).1

theorem prior (b : Bool) (l : i+1 < c.n) (u : j < c.s.size) (z : c.s.color j = o) :
    if c.rev o then
      c.posAt o b (i+1) < j → c.posAt o b (i+1) < c.posAt o b i ∧ c.posAt o b i ≤ j
    else
      j < c.posAt o b (i+1) → c.posAt o b i < c.posAt o b (i+1) ∧ j ≤ c.posAt o b i := by
  have e := c.next_offset o b l
  split at e <;> rename_i q
  · rw [ite_eq_left q]
    exact (g.toOK.consecutive e
      (Schedule.offset_bound (c.along_lt o b (by omega))) u z).1
  rw [ite_eq_right q]
  exact (g.toOK.consecutive e (Schedule.offset_bound (c.along_lt o b l)) u z).2

end OK
end Scene
end
end CubicHP.Ratio.Slide
