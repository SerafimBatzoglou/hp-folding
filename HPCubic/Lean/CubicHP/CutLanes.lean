module

public import CubicHP.RowCalendar

/-! Read a cut in its cyclic order, using the first and last n
positions of each selected parity. All indices refer to the merged
list, so bonuses and dummy deductions keep the same owners. -/
@[expose] public section
namespace CubicHP.Ratio.Slide
open Finset
open scoped Classical
noncomputable section

def rotate (m j r : ℕ) := if j+r < m then j+r else j+r-m

theorem rotate_bound {m j r : ℕ} (a : j < m) (b : r < m) : rotate m j r < m := by
  unfold rotate; split <;> omega

theorem unrotate {m j r : ℕ} (a : j < m) (b : r < m) : dist m j (rotate m j r) = r := by
  unfold rotate dist; split_ifs <;> omega

theorem rotate_dist {m j r : ℕ} (a : j < m) (b : r < m) : rotate m j (dist m j r) = r := by
  unfold rotate dist; split_ifs <;> omega

structure Schedule where
  s : Roll
  cut : ℕ
  rev : Bool → Bool

namespace Schedule

def len (c : Schedule) := c.s.length c.cut
def n (c : Schedule) := width c.len

def eligible (c : Schedule) (o : Bool) (r : ℕ) :=
  c.s.color (rotate c.s.size c.cut r) = o ∧ (if o then c.s.q ≤ r else r < c.s.q)

def select (c : Schedule) (o : Bool) (a : ℕ) :=
  tally.locate (c.eligible o) c.s.size a

def atRank (c : Schedule) (o : Bool) (a : ℕ) :=
  rotate c.s.size c.cut (c.select o a)

/-- Indices 0 through n-1 in the lower track and n through 2n-1
in the upper track, in backbone order in both layers. -/
def offset (c : Schedule) (a : ℕ) :=
  if a < c.n then a else c.len - 2*c.n + a

def pin (c : Schedule) (o : Bool) (a : ℕ) := c.atRank o (c.offset a)

structure OK (c : Schedule) : Prop where
  bound : c.cut < c.s.size
  equal : (c.s.side c.cut true).card = c.len

variable {c : Schedule} {o : Bool} {a b : ℕ}

theorem size (c : Schedule) : 2*c.n + 3 ≤ c.len ∨ c.len < 3 := by
  unfold n width; omega

theorem offset_lt (c : Schedule) (l : a < b) : c.offset a < c.offset b := by
  unfold offset; split_ifs <;> omega

theorem offset_bound (h : a < 2*c.n) : c.offset a < c.len := by
  have := c.size
  unfold offset n width at *
  split <;> omega

theorem gap (h : 0 < c.n) : c.offset (c.n-1) + 4 ≤ c.offset c.n := by
  have := c.size
  unfold offset n width at *
  split_ifs <;> omega

namespace OK
variable (g : c.OK)
include g

theorem count (o : Bool) : tally (c.eligible o) c.s.size = c.len := by
  have card : (c.s.side c.cut o).card = c.len := by cases o; rfl; exact g.equal
  refine Eq.trans ?_ card
  unfold tally
  apply card_bij (fun r _ => rotate c.s.size c.cut r)
  · intro r m
    obtain ⟨h,d⟩ := mem_filter.mp m
    have l := mem_range.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (rotate_bound g.bound l),?_⟩
    rw [unrotate g.bound l]
    exact d
  · intro r u k v e
    rw [← unrotate g.bound (mem_range.mp (mem_filter.mp u).1),e,
      unrotate g.bound (mem_range.mp (mem_filter.mp v).1)]
  · intro r m
    obtain ⟨h,d⟩ := mem_filter.mp m
    have l := mem_range.mp h
    have e := rotate_dist g.bound l
    refine ⟨_,mem_filter.mpr ⟨mem_range.mpr (dist_lt g.bound l),?_⟩,e⟩
    unfold eligible
    rw [e]
    exact d

theorem choice (o : Bool) (h : a < c.len) :
    c.select o a < c.s.size ∧ c.eligible o (c.select o a) ∧
      tally (c.eligible o) (c.select o a) = a :=
  tally.locate_spec (by rwa [g.count])

theorem chosen (o : Bool) (h : a < c.len) : c.atRank o a ∈ c.s.side c.cut o := by
  have e := g.choice o h
  refine mem_filter.mpr ⟨mem_range.mpr (rotate_bound g.bound e.1),?_⟩
  rw [atRank,unrotate g.bound e.1]
  exact e.2.1

theorem selected_lt (o : Bool) (l : a < b) (h : b < c.len) : c.select o a < c.select o b := by
  by_contra! u
  have r := tally.mono (c.eligible o) u
  rw [(g.choice o h).2.2,(g.choice o (l.trans h)).2.2] at r
  omega

theorem across (l : a < c.len) (h : b < c.len) : c.select false a < c.select true b := by
  have p : c.select false a < c.s.q := (g.choice false l).2.1.2
  have q : c.s.q ≤ c.select true b := (g.choice true h).2.1.2
  omega

theorem pin_side (o : Bool) (h : a < 2*c.n) : c.pin o a ∈ c.s.side c.cut o :=
  g.chosen o (offset_bound h)

theorem pin_color (o : Bool) (h : a < 2*c.n) : c.s.color (c.pin o a) = o :=
  (mem_filter.mp (g.pin_side o h)).2.1

theorem pin_lt (o : Bool) (h : a < 2*c.n) : c.pin o a < c.s.size :=
  mem_range.mp (mem_filter.mp (g.pin_side o h)).1

theorem pin_inj (o : Bool) (h : a < 2*c.n) (l : b < 2*c.n) (e : c.pin o a = c.pin o b) :
    a = b := by
  have r := congrArg (dist c.s.size c.cut) e
  rw [pin,pin,atRank,atRank,unrotate g.bound (g.choice o (offset_bound h)).1,
    unrotate g.bound (g.choice o (offset_bound l)).1] at r
  rcases lt_trichotomy a b with u|u|u
  · exact ((g.selected_lt o (c.offset_lt u) (offset_bound l)).ne r).elim
  · exact u
  exact ((g.selected_lt o (c.offset_lt u) (offset_bound h)).ne r.symm).elim

end OK
end Schedule
end
end CubicHP.Ratio.Slide
