module

public import HP3D.Encoding
public import HP3D.Segment

/-! One displacement per residue. The first is from a virtual origin.
The remaining displacements are precisely the moves in the output. -/
@[expose] public section
namespace HP3D
open FccHP

abbrev Path := List Site

def point (a : Path) (i : ℕ) : Site := (a.take (i+1)).sum

theorem point_step (a : Path) {i : ℕ} (h : i+1 < a.length) :
    point a (i+1) - point a i = a[i+1] := by
  unfold point
  rw [List.take_succ_eq_append_getElem h,List.sum_append,List.sum_singleton,add_sub_cancel_left]

theorem point_left (a b : Path) (i : ℕ) (h : i < a.length) :
    point (a ++ b) i = point a i := by
  unfold point
  rw [List.take_append_of_le_length h]

theorem point_right (a b : Path) (i : ℕ) :
    point (a ++ b) (a.length + i) = a.sum + point b i := by
  unfold point
  rw [Nat.add_assoc, List.take_length_add_append, List.sum_append]

theorem lattice_add {x y : Site} (a : OnFCC x) (b : OnFCC y) : OnFCC (x+y) := by
  simp only [OnFCC,Prod.fst_add,Prod.snd_add] at *
  omega

theorem lattice_sum (a : Path) (h : ∀ d ∈ a, d ∈ dirs) : OnFCC a.sum := by
  induction a with
  | nil => decide
  | cons d a ih =>
    rw [List.sum_cons]
    exact lattice_add ((show ∀ x ∈ dirs, OnFCC x by decide) d (h _ (by simp)))
      (ih fun v m => h v (List.mem_cons_of_mem _ m))

structure Route (a : Path) : Prop where
  steps : ∀ d ∈ a, d ∈ dirs
  simple : ∀ i < a.length, ∀ j < a.length, point a i = point a j → i = j

namespace Route
variable {a : Path} {w : Word} (p : Route a)

def walk (p : Route a) (h : a.length = w.length) : Fold w where
  pos i := point a i.val
  lattice i := lattice_sum (a.take (i.val + 1))
    (fun d m => p.steps d (List.mem_of_mem_take m))
  unique := by
    intro i j e
    exact Fin.ext (p.simple _ (by omega) _ (by omega) e)
  step i j e := by
    change point a j.val - point a i.val ∈ dirs
    rw [← e, point_step a (by omega)]
    exact p.steps _ (List.getElem_mem _)

theorem walk_moves (h : a.length = w.length) : moves (p.walk h) = a.tail := by
  apply List.ext_getElem
  · simp [moves,h]
  intro i hi hj
  simp only [moves,List.getElem_ofFn,walk,List.getElem_tail]
  exact point_step a (by simp at hj; omega)

theorem walk_bits (h : a.length = w.length) :
    output (p.walk h) = a.tail.flatMap encode := by
  rw [output,p.walk_moves]

end Route

/-- Twice the third coordinate in the paper's oblique basis. -/
def height (x : Site) : ℤ := x.2.1 + x.2.2 - x.1

@[simp] theorem height_add (x y : Site) : height (x+y) = height x + height y := by
  simp only [height,Prod.fst_add,Prod.snd_add]
  omega

structure Bridge (a : Path) : Prop extends Route a where
  slab : ∀ i < a.length, 0 < height (point a i) ∧ height (point a i) ≤ height a.sum

namespace Bridge
variable {a b : Path}

theorem empty : Bridge [] := ⟨⟨by simp,by simp⟩,by simp⟩

theorem top (p : Bridge a) : 0 ≤ height a.sum := by
  by_cases e : a.length = 0
  · rw [List.length_eq_zero_iff.mp e]; decide
  have q := (p.slab (a.length-1) (by omega)).1
  rw [point, Nat.sub_add_cancel (by omega), List.take_length] at q
  exact q.le

theorem append (p : Bridge a) (q : Bridge b) : Bridge (a ++ b) := by
  constructor
  · constructor
    · intro d m
      exact (List.mem_append.mp m).elim (p.steps d) (q.steps d)
    · intro i hi j hj e
      rw [List.length_append] at hi hj
      by_cases x : i < a.length
      · rw [point_left _ _ _ x] at e
        by_cases y : j < a.length
        · rw [point_left _ _ _ y] at e
          exact p.simple i x j y e
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt y)
        rw [point_right] at e
        have t := congrArg height e
        rw [height_add] at t
        have := p.slab i x
        have := q.slab k (by omega)
        omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt x)
      rw [point_right] at e
      by_cases y : j < a.length
      · rw [point_left _ _ _ y] at e
        have t := congrArg height e
        rw [height_add] at t
        have := p.slab j y
        have := q.slab k (by omega)
        omega
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt y)
      rw [point_right] at e
      exact congrArg (a.length + ·) (q.simple k (by omega) l (by omega) (add_left_cancel e))
  · intro i hi
    rw [List.length_append] at hi
    rw [List.sum_append,height_add]
    by_cases x : i < a.length
    · rw [point_left _ _ _ x]
      have := p.slab i x
      have := q.top
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt x)
    rw [point_right,height_add]
    have := q.slab k (by omega)
    have := p.top
    omega

end Bridge
end HP3D
