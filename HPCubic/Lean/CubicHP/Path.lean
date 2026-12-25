module

public import CubicHP.Encoding

/-! One displacement per residue. The first is from a virtual origin.
The remaining displacements are precisely the moves in the output. -/
@[expose] public section
namespace CubicHP.Ratio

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

structure Route (a : Path) : Prop where
  steps : ∀ d ∈ a, d ∈ dirs
  simple : ∀ i < a.length, ∀ j < a.length, point a i = point a j → i = j

namespace Route
variable {a : Path} {w : Word} (p : Route a)

def walk (p : Route a) (h : a.length = w.length) : Fold w where
  pos i := point a i.val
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

def hits (w : Word) (a : Path) : ℕ :=
  ∑ i ∈ hs w, ((hs w).filter fun j =>
    i.val+1 < j.val ∧ Adj (point a i.val) (point a j.val)).card

variable {u v : Word} {a b : Path}

theorem walk_hits (p : Route a) (h : a.length = u.length) :
    (p.walk h).score = hits u a := rfl

def up : Site := (0,0,1)

/-- Every word, including the empty one, has a straight candidate. -/
theorem vertical (n : ℕ) : Route (List.replicate n up) := by
  constructor
  · intro d hd
    rw [(List.mem_replicate.mp hd).2]
    decide
  · intro i hi j hj e
    rw [List.length_replicate] at hi hj
    have z (m : ℕ) : (List.replicate m up).sum = ((0 : ℤ), (0 : ℤ), (m : ℤ)) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ,List.sum_cons,ih]
        simp [up,Prod.mk_add_mk,add_comm]
    rw [point,point,List.take_replicate,List.take_replicate,min_eq_left hi,min_eq_left hj,
      z,z] at e
    simpa using e

abbrev Run := ℕ × Site

def expand (s : List Run) : Path := s.flatMap fun r => List.replicate r.1 r.2

def Short (k : ℕ) (p : Path) := ∃ s : List Run, s.length ≤ k ∧ expand s = p

theorem Short.append {k l : ℕ} (p : Short k a) (q : Short l b) : Short (k+l) (a ++ b) := by
  obtain ⟨s,m,rfl⟩ := p
  obtain ⟨t,n,rfl⟩ := q
  exact ⟨s ++ t, by rw [List.length_append]; omega, by simp [expand]⟩

theorem Short.mono {k l : ℕ} (p : Short k a) (h : k ≤ l) : Short l a := by
  obtain ⟨s,m,rfl⟩ := p
  exact ⟨s,le_trans m h,rfl⟩

theorem short_vertical (n : ℕ) : Short 1 (List.replicate n up) :=
  ⟨[(n,up)],le_rfl,by simp [expand]⟩

structure Candidate (w : Word) (b : ℕ) (p : Path) : Prop where
  span : p.length = w.length
  route : Route p
  short : Short b p

def Maximizes (b : ℕ) (pick : Word → Path) :=
  ∀ w, Candidate w b (pick w) ∧
    ∀ p, Candidate w b p → hits w p ≤ hits w (pick w)

end CubicHP.Ratio
