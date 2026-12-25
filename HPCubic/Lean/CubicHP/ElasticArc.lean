module

public import CubicHP.ElasticRay

/-! An elementary step replaced by a detour of length 2h+1.
The final root belongs to the next step for the separation test. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

inductive Turn where
  | fixed | vert | up | down | out | back
  deriving DecidableEq

def Turn.left : Turn → Shape
  | .fixed => .dot
  | .vert => .drop
  | .up | .back => .plus
  | .down => .minus
  | .out => .inner

def Turn.right : Turn → Shape
  | .fixed => .dot
  | .vert => .drop
  | .up | .out => .plus
  | .down => .minus
  | .back => .inner

structure Arc where
  p : Site
  q : Site
  kind : Turn

namespace Arc
def a (e : Arc) : Ray := ⟨e.p,e.kind.left⟩
def b (e : Arc) : Ray := ⟨e.q,e.kind.right⟩

def proper (e : Arc) : Bool :=
  match e.kind with
  | .fixed => true
  | .vert => X e.p ≠ X e.q || Y e.p ≠ Y e.q
  | .up | .down => decide (Z e.p ≠ Z e.q)
  | .out => X e.q = X e.p+1 && Y e.q = Y e.p
  | .back => X e.p = X e.q+1 && Y e.p = Y e.q

def check (e : Arc) : Bool :=
  decide (Adj e.p e.q) && e.proper && e.a.safe && (e.kind = .fixed || e.b.safe)

def boxes (e : Arc) : List Box :=
  if e.kind = .fixed then [e.a.box 0] else [e.a.box 0,e.b.box 1]

def draw (e : Arc) (h j : ℕ) : Site :=
  if j ≤ h then e.a.point h j else e.b.point h (2*h+1-j)

variable {e : Arc} {h i j : ℕ}

theorem beginAt (e : Arc) (h : ℕ) : e.draw h 0 = e.p := by
  simp [draw,Ray.root,a]

theorem endAt (e : Arc) (h : ℕ) : e.draw h (2*h+1) = e.q := by
  rw [draw,ite_eq_right (by omega),Nat.sub_self,Ray.root]
  rfl

theorem contained (e : Arc) (h : ℕ) (u : j < 2*h+1)
    (fix : e.kind = .fixed → h = 0) :
    ∃ B ∈ e.boxes, B.Has (e.draw h j) := by
  unfold draw
  split
  · exact ⟨e.a.box 0, by unfold boxes; split <;> simp, e.a.boxed h (Nat.zero_le j)⟩
  have ne : e.kind ≠ .fixed := fun r => by have := fix r; omega
  exact ⟨e.b.box 1,by simp [boxes,ne],e.b.boxed h (show 1 ≤ 2*h+1-j by omega)⟩

theorem inside (ok : e.check) (fix : e.kind = .fixed → h = 0) (u : j < 2*h+1) :
    Home (e.draw h j) ∨ Outside false false false (e.draw h j) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  unfold draw
  split
  · exact Ray.inside ok.1.2 _ _
  exact Ray.inside (ok.2.resolve_left fun r => by have := fix r; omega) _ _

theorem turn_step (e : Arc) (s : Adj e.p e.q) (h : ℕ) :
    Adj (e.a.point h h) (e.b.point h h) := by
  obtain ⟨p,q,k⟩ := e
  have eq : (Arc.mk p q k).b.point h h - (Arc.mk p q k).a.point h h = q - p := by
    cases k <;> simp [a,b,Turn.left,Turn.right,Ray.point,Prod.mk_sub_mk,X,Y,Z] <;> rfl
  exact show _ ∈ dirs from eq.symm ▸ s

/-- At odd height the inner tip may share a sum with the outer
strand. Its difference y-x then exceeds the entire outer strand. -/
theorem distinct (s : Adj e.p e.q) (d : e.proper) (l : i ≤ h) (r : j ≤ h) :
    e.a.point h i ≠ e.b.point h j := by
  obtain ⟨p,q,k⟩ := e
  have ne : p ≠ q := by
    rintro rfl
    have a : (0 : Site) ∈ dirs := by simpa [Adj] using s
    exact (by decide : (0 : Site) ∉ dirs) a
  intro eq
  cases k <;> simp [proper,a,b,Turn.left,Turn.right,Ray.point] at d eq
  all_goals first | exact ne eq | (try split_ifs at eq) <;>
    (try simp only [Prod.mk.injEq] at eq) <;> omega

theorem run (ok : e.check) (fix : e.kind = .fixed → h = 0) :
    Weave.Run (e.draw h) (2*h+1) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have f : e.a.shape = .dot → h = 0 := by
    apply fun x => fix ?_
    unfold a at x
    cases a : e.kind <;> simp [a,Turn.left] at x ⊢
  have g : e.b.shape = .dot → h = 0 := by
    apply fun x => fix ?_
    unfold b at x
    cases a : e.kind <;> simp [a,Turn.right] at x ⊢
  have u := ok.1.1.1
  have v := ok.1.1.2
  constructor
  · intro i hi j hj eq
    unfold draw at eq
    split_ifs at eq
    · exact Ray.unique f (by omega) (by omega) eq
    · exact False.elim (distinct u v (by omega) (by omega) eq)
    · exact False.elim (distinct u v (by omega) (by omega) eq.symm)
    have := Ray.unique g (by omega) (by omega) eq
    omega
  intro i hi
  unfold draw
  split_ifs
  · exact Ray.step f (by omega)
  · rw [show 2*h+1-(i+1) = h by omega,show i = h by omega]
    exact turn_step e u h
  · omega
  rw [show 2*h+1-i = 2*h+1-(i+1)+1 by omega]
  exact adj_symm (Ray.step g (by omega))

end Arc
end CubicHP.Ratio.Elastic
