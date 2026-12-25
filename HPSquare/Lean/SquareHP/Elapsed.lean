module

public import SquareHP.AnchorTimes

/-! Elapsed time on an arbitrary subarc in either traversal order.
    Keep integer times so inside and outside estimates use one arithmetic. -/
@[expose] public section
namespace SquareHP.Wall

def elapsed (r : Bool) (a b t : ℕ) : ℤ :=
  if r then (b:ℤ)-t else (t:ℤ)-a

def atElapsed (r : Bool) (a b : ℕ) (i : ℤ) : ℕ :=
  (if r then (b:ℤ)-i else (a:ℤ)+i).toNat

theorem span {a b t : ℕ} (r : Bool) (u : a ≤ t) (v : t ≤ b) :
    0 ≤ elapsed r a b t ∧ elapsed r a b t ≤ (b:ℤ)-a ∧
    atElapsed r a b (elapsed r a b t) = t := by
  unfold atElapsed elapsed
  split <;> omega

variable {w : Word} (f : Fold w) (A : Chart) (r : Bool) {a b : ℕ}

def route (a b : ℕ) (i : ℤ) := A.map (f.atTime (atElapsed r a b i))

theorem route_start (a b : ℕ) :
    route f A r a b 0 = A.map (pick r (f.atTime a) (f.atTime b)) := by
  cases r <;> simp [route,atElapsed,pick]

theorem route_end (a b : ℕ) :
    route f A r a b ((b:ℤ)-a) = A.map (pick r (f.atTime b) (f.atTime a)) := by
  have u : atElapsed r a b ((b:ℤ)-a) = pick r b a := by
    cases r <;> simp [atElapsed,pick]
  rw [route,u]
  cases r <;> rfl

theorem route_speed (len : b < w.length) {i j : ℤ}
    (l : 0 ≤ i) (u : i ≤ j) (v : j ≤ (b:ℤ)-a) :
    Box.dist (route f A r a b i) (route f A r a b j) ≤ j-i := by
  rw [route,route,A.dist]
  let x := atElapsed r a b i
  let y := atElapsed r a b j
  have d : a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b ∧
      ((x:ℤ)-y = j-i ∨ (y:ℤ)-x = j-i) := by
    unfold x y atElapsed
    split <;> omega
  change Box.dist (f.atTime x) (f.atTime y) ≤ j-i
  rcases le_total x y with p|p
  · have := f.time_distance p (by omega : y < w.length)
    omega
  · rw [Box.dist_comm]
    have := f.time_distance p (by omega : x < w.length)
    omega

theorem route_arc {x y : HPos w} (le : x.val.val ≤ y.val.val) {p : Site}
    (m : p ∈ f.arc x y) :
    ∃ i, 0 ≤ i ∧ i ≤ (y.val.val:ℤ)-x.val.val ∧
      route f A r x.val.val y.val.val i = A.map p := by
  obtain ⟨t,k,e⟩ := Finset.mem_image.mp m
  have h := Finset.mem_Icc.mp k
  rw [min_eq_left le,max_eq_right le] at h
  obtain ⟨u,v,h'⟩ := span r h.1 h.2
  exact ⟨_,u,v,by rw [route,h',e]⟩

end SquareHP.Wall
