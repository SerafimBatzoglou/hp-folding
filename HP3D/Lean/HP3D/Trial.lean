module

public import HP3D.FreeSlot

/-! Loss at a fixed station column. If it is missing, the gap
immediately before it made an unsuccessful request. Interior
losses are bounded by the product of two Boolean tests. -/
@[expose] public section
namespace HP3D.Lower.Slide
open Grid FccHP Finset

variable (s : Slide)

def previous (k : ℕ) (x : ℤ) := x + (if k%2 = 0 then 0 else 1) - color k

def trial (k x : ℕ) : Prop := s.active k ∧ s.t+2 ≤ x ∧ x+(s.t+2) < s.w
instance (s : Slide) (k x : ℕ) : Decidable (s.trial k x) := by unfold trial; infer_instance

def hit (a : Gaps) (r k x : ℕ) : Bool :=
  let y := previous k x
  Profile.missed a (s.read r k y) && Profile.reserved a (s.read r (target k) y)

def charge (a : Gaps) (r k x : ℕ) := if s.trial k x then s.hit a r k x else true

def cost (a : Gaps) (r k : ℕ) :=
  ∑ x ∈ range s.w, if s.charge a r k x then 1 else 0

variable {s} {a : Gaps} {r k x : ℕ} {B : Finset Site}

theorem trial_band (h : s.trial k x) : s.band (previous k x) := by
  have := face k
  unfold trial at h
  unfold band previous
  split <;> omega

theorem prev_port {i : ℕ} (h : (s.row k).pointAt (i+1) = pt x (color k) (level k)) :
    (s.row k).port i = previous k x := by
  have e := congrFun h 0
  simp only [Row.pointAt,row,Row.along,Row.port,Row.line,px,decide_eq_true_eq,
    Nat.cast_add,Nat.cast_one,previous] at e ⊢
  by_cases u : k%2 = 0 <;> simp only [u,ite_true,ite_false] at e ⊢ <;> omega

theorem incurs (hk : k ≤ s.last) (h : s.kept a r k B)
    (e : site (pt x (color k) (level k)) ∉ B) :
    s.charge a r k x = true := by
  unfold charge
  split
  next g =>
    have b := trial_band g
    obtain ⟨i,l,t⟩ := s.common hk (x:=x) (by unfold trial at g; omega) (by unfold trial at g; omega)
    obtain ⟨j,rfl,f,u⟩ := h i l (by rwa [t])
    have p := prev_port t
    rw [permission,p,allowed] at u
    simp [b,g.1] at u
    simp only [hit,s.read_port hk r b p,Bool.and_eq_true]
    exact ⟨f,u⟩
  rfl

theorem near (hk : k ≤ s.last) (h : s.kept a r k B) :
    Near (bar 0 (color k) (level k) (s.w-1)) B (s.cost a r k) := by
  let f := fun x : ℕ => site (pt x (color k) (level k))
  refine ⟨((range s.w).filter fun x => s.charge a r k x).image f,?_,?_⟩
  · unfold cost; rw [← card_filter]; exact card_image_le
  intro p hp
  obtain ⟨x,l,rfl⟩ := mem_image.mp hp
  rw [mem_range] at l
  rw [zero_add]
  by_cases t : f x ∈ B
  · exact mem_union_left _ t
  exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
    ⟨mem_range.mpr (by have := s.wide; omega),incurs hk h t⟩,rfl⟩)

theorem transverse (h : r+s.len ≤ a.length) :
    let b := Profile.segment a r s.len
    7*s.len + 2*positives b ≤
      2*value 6 b + 18*(∑ k ∈ range (2*s.N), s.cost a r k) + 36*(s.w+s.N) := by
  obtain ⟨B,t,g⟩ := build_rows h
  have f := t.score (s.cost a r) fun k e => near e (g k e)
  rwa [t.length] at f

end HP3D.Lower.Slide
