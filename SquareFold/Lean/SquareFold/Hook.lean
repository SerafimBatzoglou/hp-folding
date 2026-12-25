module

public import SquareFold.Bonuses

/-! An arm with a hook is a one-row switch followed by a height-three
rise. The intermediate H is immediately above the original anchor. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

variable {d e u v : ℤ}

def hook (a b : ℤ) (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1) :
    Arm (a+b) 4 True True := by
  let p := short a (by omega) oa
  let q : Arm b 3 (a=1) True := excursion (a := (b-3)/2) (k := 1) (by omega)
    (by omega) (by omega) (by omega) (by intros; omega) (by intros; omega)
  let r := p.lane.stack q.lane
  exact {
    path := r.path
    up := by decide
    span := r.span
    start := r.start
    finish := r.finish
    unique := r.unique
    step := r.step
    box := by
      intro i il ir
      refine ⟨?_,r.band i il ir⟩
      change (p.lane.joinPath q.lane i).1 ≤ 0
      by_cases t : i ≤ a
      · rw [p.lane.below q.lane t]
        exact (p.box i il t).1
      rw [p.lane.above q.lane (by omega)]
      have x := (q.box (i-a) (by omega) (by omega)).1
      change 0 + (q.path (i-a)).1 ≤ 0
      omega
    bottom := fun i l r' y => ⟨trivial,(r.bottom i l r' y).2⟩
    top := by
      intro i l r' _
      have up : (r.path i).2 ≤ 4 := (r.band i l r'.le).2
      exact lt_of_le_of_ne up fun eq => (r.top i l r' eq).1 trivial
  }

theorem hook_point (a b : ℤ) (ha : 3 ≤ a) (hb : 3 ≤ b) (oa : a%2=1) (ob : b%2=1) :
    (hook a b ha hb oa ob).path a = (0,1) := by
  simp only [hook,Lane.stack,Lane.joinPath,ite_eq_left le_rfl,Arm.lane]
  exact (short a (by omega) oa).finish

namespace Layer
variable {n R : ℤ} {F I G J : Prop} {M : ℤ → Prop} (p : Layer d e 4 0 F I G J)

theorem earns_hook_left (room : d+e < R) (outer : R < n) (a : 3 ≤ u) (b : u < d)
    (z : p.left.path u = (0,1)) (l : M 0) (r : M u) : p.Earn n R M (0,u) := by
  have he := p.right.span
  refine ⟨?_,?_,Or.inr (show u<R by omega),l,r,?_,?_,?_⟩
  · unfold onArms; dsimp only; omega
  · unfold onArms; dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only
    rw [p.left_place R (by omega),p.left_place R b.le,p.left.start,z]
    decide

theorem earns_hook_right (room : d+e < R) (outer : R < n) (a : 3 ≤ v) (b : v < e)
    (z : p.right.path v = (0,1)) (l : M R) (r : M (R-v)) : p.Earn n R M (R-v,R) := by
  have hd := p.left.span
  refine ⟨?_,?_,Or.inl (show 0<R-v by omega),r,l,?_,?_,?_⟩
  · unfold onArms; dsimp only; omega
  · unfold onArms; dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only
    rw [p.right_place room (by omega),p.right_place room (by omega),sub_self,
      show R-(R-v)=v by omega,p.right_start,rightPath,z]
    decide

theorem pays_hook_left (room : d+e < R) (outer : R < n) (a : 3 ≤ u) (b : u < d)
    (x : p.left.path u = (0,1)) (l : M 0) (l' : M u) (ld : M d) (re : M (R-e)) :
    p.Pays n R M (1+point (R-d-e)) := by
  apply p.finish_layer room outer ld re {(0,u)}
  · simpa using p.earns_hook_left room outer a b x l l'
  simp only [Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem pays_hook_right (room : d+e < R) (outer : R < n) (c : 3 ≤ v) (g : v < e)
    (y : p.right.path v = (0,1)) (r : M R) (r' : M (R-v)) (ld : M d) (re : M (R-e)) :
    p.Pays n R M (1+point (R-d-e)) := by
  apply p.finish_layer room outer ld re {(R-v,R)}
  · simpa using p.earns_hook_right room outer c g y r r'
  simp only [Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem pays_hooks (room : d+e < R) (outer : R < n)
    (a : 3 ≤ u) (b : u < d) (c : 3 ≤ v) (g : v < e)
    (x : p.left.path u = (0,1)) (y : p.right.path v = (0,1))
    (l : M 0) (r : M R) (l' : M u) (r' : M (R-v)) (ld : M d) (re : M (R-e)) :
    p.Pays n R M (3+point (R-d-e)) := by
  have z : p.Earn n R M (u,R-v) := by
    refine ⟨?_,?_,Or.inl (show 0<u by omega),l',r',?_,?_,?_⟩
    · unfold onArms; dsimp only; omega
    · unfold onArms; dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [p.left_place _ b.le,p.right_place room (by omega),show R-(R-v)=v by omega,
        rightPath,x,y]
      decide
  let S : Finset (ℤ × ℤ) := {(0,u),(R-v,R),(u,R-v)}
  have card : S.card=3 := by
    rw [Finset.card_triple_eq_three_iff]
    simp only [Ne,Prod.mk.injEq]
    omega
  rw [← card]
  apply p.finish_layer room outer ld re
  · intro w hw
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact p.earns_hook_left room outer a b x l l'
    · exact p.earns_hook_right room outer c g y r r'
    · exact z
  simp only [S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

end Layer
end SquareFold.Rung
