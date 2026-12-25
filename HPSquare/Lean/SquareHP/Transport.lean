module

public import SquareHP.Arms

/-! For each fixed arm r, a signed face function certifies transport of an
    integer from arm a to arm b. The integer is the change between the two
    gaps at r. Transport is additive and is unique for each pair of arms. -/
@[expose] public section
namespace SquareHP.Arms
open Flux
variable {w : Word} {n : ℕ} (A : Arms w n) (f : Fold w)

def Transport (r a b : Fin n) (d : ℤ) : Prop :=
  ∃ F : Site → ℤ, Vanish F ∧
  (∀ x y, Adj x y → x ∉ A.sites f →
    jump F x y = f.flow (A.base b) x y - f.flow (A.base a) x y) ∧
  (∀ u v, (A.before r).Contains u → (A.afterGap r).Contains v →
    f.lhs F v - f.lhs F u = d)

namespace Transport
variable {A f} {r a b c : Fin n} {d e : ℤ}

theorem refl (r a : Fin n) : A.Transport f r a a 0 := by
  refine ⟨fun _ => 0, ⟨0,fun _ _ => rfl⟩,?_,?_⟩
  · intros; simp [jump]
  · intros; simp [Fold.lhs]

theorem symm (h : A.Transport f r a b d) : A.Transport f r b a (-d) := by
  obtain ⟨F,⟨L,v⟩,j,k⟩ := h
  refine ⟨fun z => -F z,⟨L,fun z hz => by simp [v z hz]⟩,?_,?_⟩
  · intro x y t o
    have h := j x y t o
    unfold jump at h ⊢
    dsimp only
    omega
  · intro u v cu cv
    have h := k u v cu cv
    unfold Fold.lhs at h ⊢
    dsimp only
    omega

theorem trans (h : A.Transport f r a b d) (g : A.Transport f r b c e) :
    A.Transport f r a c (d+e) := by
  obtain ⟨F,v,j,k⟩ := h
  obtain ⟨G,u,l,m⟩ := g
  refine ⟨_,v.combine u (· + ·) rfl,?_,?_⟩
  · intro x y t o
    have h := j x y t o
    have h' := l x y t o
    unfold jump at h h' ⊢
    dsimp only
    omega
  · intro x y cx cy
    have h := k x y cx cy
    have h' := m x y cx cy
    unfold Fold.lhs at h h' ⊢
    dsimp only
    omega

theorem loop (h : A.Transport f r a a d) : d = 0 := by
  obtain ⟨F,v,j,k⟩ := h
  have s : Supported F (A.sites f) := by
    intro x y t ne
    constructor
    · by_contra o
      exact ne ((j x y t o).trans (sub_self _))
    · by_contra o
      have h := j y x (adj_symm t) o
      rw [jump_symm,sub_self,neg_eq_zero] at h
      exact ne h
  obtain ⟨u,cu,eu⟩ := A.escaped f v s (A.before r)
  obtain ⟨z,cz,ez⟩ := A.escaped f v s (A.afterGap r)
  rw [← k _ _ cu cz,eu,ez,sub_self]

theorem unique (h : A.Transport f r a b d) (g : A.Transport f r a b e) : d = e :=
  sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (h.trans g.symm).loop)

end Transport

def point (a r : Fin n) (m : ℤ) : ℤ := if a = r then m else 0

theorem point_eq {i : Idx w} (hi : i ∈ hs w) {r : Fin n} {u v : ℕ}
    (cu : (A.before r).Contains u) (cv : (A.afterGap r).Contains v) (m : ℤ) :
    point (A.label i) r m =
    (if i.val ≤ v then m else 0) - (if i.val ≤ u then m else 0) := by
  obtain ⟨uv,c⟩ := A.brackets r u v cu cv
  simp only [point,← c i hi]
  split_ifs <;> omega

theorem move_forward (tail : Tailed w) {i j : Idx w} (hi : i ∈ hs w) (m : j ∈ f.mates i)
    (ord : i.val < j.val) (r : Fin n) :
    A.Transport f r (A.label i) (A.label j)
      (point (A.label i) r (f.mark i j) - point (A.label j) r (f.mark i j)) := by
  refine ⟨f.winding i j,f.vanish _ _,fun _ _ => A.outside f hi m,?_⟩
  intro u v cu cv
  have hj := (f.mem_mates.mp m).1
  have h := (tail i hi j hj ord).1
  rw [A.point_eq hi cu cv,A.point_eq hj cu cv,
    f.propagate m ord (by omega) (Gap.step cv),f.propagate m ord (by omega) (Gap.step cu),
    (f.ends tail hi m ord).2]
  omega

theorem move (tail : Tailed w) {i j : Idx w} (hi : i ∈ hs w) (m : j ∈ f.mates i) (r : Fin n) :
    A.Transport f r (A.label i) (A.label j)
      (point (A.label i) r (f.mark i j) - point (A.label j) r (f.mark i j)) := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e =>
    f.mate_ne m (congrArg f.pos (Fin.ext e))) with ord|ord
  · exact A.move_forward f tail hi m ord r
  · have h := (A.move_forward f tail (f.mem_mates.mp m).1 (f.mate_symm hi m) ord r).symm
    rw [neg_sub, (f.ends tail (f.mem_mates.mp m).1 (f.mate_symm hi m) ord).2] at h
    exact h

end SquareHP.Arms
