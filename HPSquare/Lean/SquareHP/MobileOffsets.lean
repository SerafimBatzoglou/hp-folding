module

public import SquareHP.MatchingLabels

/-! Flatten the three blocks of pieces in input order. Use explicit
    quotient arithmetic in the inverse map, including when m = q. -/
@[expose] public section
namespace SquareHP.Rails.Instance
variable (A : Instance)

def start (i : ℕ) :=
  if i < A.s.m then 10*i
  else if i < A.s.m+3*A.s.q then 10*A.s.m+5*(i-A.s.m)
  else 10*A.s.m+15*A.s.q+30*(i-(A.s.m+3*A.s.q))

def owner (j : ℕ) :=
  if j < 10*A.s.m then j/10
  else if j < 10*A.s.m+15*A.s.q then A.s.m+(j-10*A.s.m)/5
  else A.s.m+3*A.s.q+(j-(10*A.s.m+15*A.s.q))/30

def offset (j : ℕ) := j-A.start (A.owner j)

theorem length_eq (i : ℕ) :
    A.stock.len i = if i < A.s.m then 10 else if i < A.s.m+3*A.s.q then 5 else 30 := by
  simp only [Strip.Inventory.len,A.frame_iff,A.token_iff]
  split_ifs <;> omega

variable {i j k : ℕ}

theorem owner_start (h : j < A.stock.len i) :
    A.owner (A.start i+j) = i := by
  rw [A.length_eq] at h
  unfold owner start
  split_ifs at * <;> omega

theorem offset_start (h : j < A.stock.len i) :
    A.offset (A.start i+j) = j := by
  rw [offset,A.owner_start h]
  omega

theorem address (h : j < A.s.groups) :
    A.owner j ∈ A.stock.I ∧ A.offset j < A.stock.len (A.owner j) ∧
      A.start (A.owner j)+A.offset j = j := by
  have := A.s.enough
  unfold Size.groups at h
  rw [A.index_iff,A.length_eq]
  unfold offset start owner
  split_ifs <;> omega

theorem catalog : Strip.Catalog A.stock.I A.start A.stock.len A.s.groups := by
  have l (k) : 2 ≤ A.stock.len k ∧ A.stock.len k ≤ 30 := by
    rw [A.length_eq]
    split_ifs <;> omega
  refine ⟨fun i _ => l i,?_,?_⟩
  · intro i h
    rw [A.index_iff] at h
    rw [A.length_eq]
    unfold start Size.groups
    have := A.s.enough
    split_ifs <;> omega
  intro i _ k _ ne
  by_contra! bad
  let x := max (A.start i) (A.start k)
  have eq (t : ℕ) (a : A.start t ≤ x) (b : x < A.start t + A.stock.len t) :
      A.owner x = t := by
    have z := A.owner_start (show x-A.start t < A.stock.len t by omega)
    rwa [show A.start t + (x-A.start t) = x by omega] at z
  have := l i
  have := l k
  exact ne ((eq i (le_max_left _ _) (by unfold x; omega)).symm.trans
    (eq k (le_max_right _ _) (by unfold x; omega)))

end SquareHP.Rails.Instance
