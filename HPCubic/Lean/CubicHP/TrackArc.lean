module

public import CubicHP.TrackBoxTime

/-! A timed piece with named ends. Consecutive pieces separated
by one step can be checked independently in disjoint regions. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

structure Arc (f : Line) (a b : ℕ) (x y : Site) (P : Site → Prop) : Prop
    extends Piece f a b P where
  start : f a = x
  stop : f b = y

namespace Arc
variable {f g : Line} {a b c d : ℕ} {x y z w : Site} {P Q R : Site → Prop}

theorem one (a : ℕ) (x : Site) : Arc (fun _ => x) a a x x (fun p => p = x) := by
  exact ⟨⟨le_rfl,fun _ _ _ => rfl,fun _ _ _ => by omega,fun _ _ _ _ _ _ _ => by omega⟩,rfl,rfl⟩

theorem region (v : Arc f a b x y P) (r : ∀ p, P p → R p) : Arc f a b x y R :=
  ⟨⟨v.order,fun i l h => r _ (v.mem i l h),v.step,v.simple⟩,v.start,v.stop⟩

theorem run (v : Arc f 0 b x y P) : Weave.Run f b :=
  ⟨fun i l j r => v.simple i (Nat.zero_le _) l j (Nat.zero_le _) r,
    fun i l => v.step i (Nat.zero_le _) l⟩

theorem chain (v : Arc f a b x y P) (u : Arc g c d z w Q) (e : b+1 = c)
    (t : Adj y z) (r : ∀ p, P p → Q p → False) :
    Arc (Double.join f b g) a d x w (fun p => P p ∨ Q p) := by
  have := v.order
  have := u.order
  refine ⟨⟨by omega,?_,?_,?_⟩,?_,?_⟩
  · intro i l h
    unfold Double.join
    split
    · exact .inl (v.mem i l (by omega))
    exact .inr (u.mem i (by omega) h)
  · intro i l h
    rcases lt_trichotomy i b with m|rfl|m
    · rw [Double.join_left _ _ m.le,Double.join_left _ _ m]
      exact v.step _ l m
    · rw [Double.join_left _ _ le_rfl,Double.join_right _ _ (by omega),e,v.stop,u.start]
      exact t
    rw [Double.join_right _ _ m,Double.join_right _ _ (by omega)]
    exact u.step _ (by omega) h
  · intro i l h j m n k
    unfold Double.join at k
    split_ifs at k
    · exact v.simple i l (by omega) j m (by omega) k
    · exact False.elim (r _ (v.mem i l (by omega)) (k.symm ▸ u.mem j (by omega) n))
    · exact False.elim (r _ (v.mem j m (by omega)) (k ▸ u.mem i (by omega) h))
    exact u.simple i (by omega) h j (by omega) n k
  · rw [Double.join_left _ _ v.order,v.start]
  rw [Double.join_right _ _ (by omega),u.stop]

end Arc

def arch (x y X' Y' z : ℤ) (a b i : ℕ) : Site :=
  if i ≤ (a+b)/2 then (x,y,z+a-i) else (X',Y',z+i-b)

def Columns (x y X' Y' z : ℤ) (p : Site) :=
  (X p = x ∧ Y p = y ∨ X p = X' ∧ Y p = Y') ∧ Z p ≤ z

theorem arch_arc (x y X' Y' z : ℤ) {a b : ℕ} (l : a < b) (h : (b-a)%2 = 1)
    (u : x = X' ∧ (y+1 = Y' ∨ Y'+1 = y) ∨ y = Y' ∧ (x+1 = X' ∨ X'+1 = x)) :
    Arc (arch x y X' Y' z a b) a b (x,y,z) (X',Y',z) (Columns x y X' Y' z) := by
  refine ⟨⟨l.le,?_,?_,?_⟩,?_,?_⟩
  · intro i v w
    unfold arch
    split
    · exact ⟨.inl ⟨rfl,rfl⟩,by simp only [Z]; omega⟩
    exact ⟨.inr ⟨rfl,rfl⟩,by simp only [Z]; omega⟩
  · intro i v w
    unfold arch
    split_ifs <;> simp [Adj,dirs,Prod.mk_sub_mk] <;> omega
  · intro i v w j r s
    unfold arch
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · simp [arch,show a ≤ (a+b)/2 by omega]
  simp [arch,show ¬b ≤ (a+b)/2 by omega]

end CubicHP.Ratio.Slide.Board
