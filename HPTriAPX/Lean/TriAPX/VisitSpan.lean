module
public import TriAPX.Insert

/-! Intervals from first to last H, addressed by visit number. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k : ℕ} {T : ℤ} (A : Outer k T)

def first (i : Fin (8*k)) : ℤ := A.slideText.pos (owner i)
def last (i : Fin (8*k)) : ℤ := A.first i + 4*A.slideText.tag (owner i) + 6
def window (i : Fin (8*k)) (t : ℤ) := A.first i ≤ t ∧ t ≤ A.last i

theorem first_eq (i : Fin (8*k)) : A.first i =
    (A.incoming (l := 2*A.S.K) (by have := A.S.down; omega)).path.len + A.socket i i.isLt + 1 := by
  unfold first slideText
  rw [A.position]
  unfold tick
  simp only [index_owner]
  rfl

theorem last_eq (i : Fin (8*k)) : A.last i =
    (A.incoming (l := 2*A.S.K) (by have := A.S.down; omega)).path.len + A.socket i i.isLt +
      Strip.steps (A.rack.unit i i.isLt).j - 1 := by
  have e : (A.rack.unit i i.isLt).j = A.rack.markSize (owner i).1 :=
    (Int.toNat_of_nonneg (A.rack.unit i i.isLt).label.le).symm
  rw [last,A.first_eq,e,Strip.steps]
  change _ + 4*(A.rack.markSize (owner i).1 : ℤ) + 6 = _
  omega

theorem visit_order {i j : Fin (8*k)} (h : i < j) : A.last i+3 ≤ A.first j := by
  rw [A.last_eq,A.first_eq]
  have := A.apart i.isLt j.isLt h
  omega

theorem between {i : Fin (8*k)} {t : ℤ} (m : A.window i t) :
    0 ≤ t ∧ t ≤ A.slide.len := by
  have x := A.slide_traces.length
  have y := A.slideText.stop (owner i)
  unfold window last first at m
  omega

theorem window_order {i j : Fin (8*k)} {x y : ℤ} (h : i < j)
    (m : A.window i x) (n : A.window j y) : x < y := by
  have := A.visit_order h
  unfold window at m n
  omega

theorem across {i j : Fin (8*k)} (h : i.val+1 = j.val) :
    A.first j - A.last i = A.elapsed j.val (by omega) j.isLt := by
  let cost (t : ℕ) (g : t < 8*k) := A.socket t g + Strip.steps (A.rack.unit t g).j - 1
  have f : ∀ t (g : t < 8*k), t = i.val → cost t g = cost i i.isLt := by
    rintro t g rfl; rfl
  have u := f (j.val-1) (by omega) (by omega)
  unfold cost at u
  rw [A.first_eq,A.last_eq,elapsed,u]
  omega

variable {α : Type} [Fintype α] {B : Triples α} (I : A.slideText.Insert B)

theorem mark_window (i : Fin (8*k)) : A.window i (I.read (I.mark (owner i))) :=
  I.mark_range _

theorem read_order {i j : Fin (8*k)} (h : i < j) :
    I.read (I.mark (owner i)) < I.read (I.mark (owner j)) :=
  A.window_order h (A.mark_window I i) (A.mark_window I j)

theorem block_window {i : Fin (8*k)} {z : Idx B.word}
    (m : z ∈ block B.word (I.mark (owner i))) : A.window i (I.read z) := by
  have := I.extent m
  unfold window last first
  omega

end TriAPX.Slots.Outer
