module

public import CubicHP.StackRank

/-! Compute ranks and invert them by a unique match in the original numbered occurrence list. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Positions

open Amplify Clause Normalize
variable {U R : Type} {k : U → R} {x : U → Tape}
    {p : U → Problem} {o : ∀ u, Occ (p u).rows} {j : ∀ u, Fin (p u).vars}
open Expansion

theorem rank_fast (h : Supplies k x p) (w : Count k x (fun u => (j u).val))
    (i : Count k x (Games.atIndex (fun u => slots (p u)) o)) :
    Count k x (fun u => rank (layout (p u)) (j u) (o u)) := by
  apply Count.filter (fun u => slots (p u))
    (fun u e => (layout (p u)).var e = j u ∧ (Edges.index e).val < (Edges.index (o u)).val)
    (h.rows.mul (.const k x 3))
  intro V f z e src ix
  have q : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
  have same := match_var (o := e) (j := fun v => j (f v)) q (Pins.count_from w src) ix
  apply (same.andBits (Pins.less ix (Pins.count_from i src))).congr
  intro v
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  rfl

theorem unique {l m : ℕ} (F : Formula l m) (v : Fin m) (a : Occ l)
    (i : Fin (fiber F v).card) :
    a = point F v i ↔ F.var a = v ∧ rank F v a = i.val := by
  constructor
  · rintro rfl
    exact ⟨owner F v i,rank_point F v i⟩
  · rintro ⟨e,b⟩
    obtain ⟨j,rfl⟩ := covered F a e
    rw [rank_point] at b
    exact congrArg (point F v) (Fin.ext b)

theorem point_fast (h : Supplies k x p) (w : Count k x (fun u => (j u).val))
    {i : ∀ u, Fin (fiber (layout (p u)) (j u)).card} (t : Count k x (fun u => (i u).val)) :
    Count k x (Games.atIndex (fun u => slots (p u))
      (fun u => point (layout (p u)) (j u) (i u))) := by
  apply Count.locate _ _ (h.rows.mul (.const k x 3))
  intro V f z e src ix
  have q : Supplies _ _ (fun v => p (f v)) := src.trans (Fast.pull h f)
  have same := match_var (o := e) (j := fun v => j (f v)) q (Pins.count_from w src) ix
  have a := rank_fast (o := e) (j := fun v => j (f v)) q (Pins.count_from w src) ix
  apply (same.andBits (a.eq (Pins.count_from t src))).congr
  intro v
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,unique]

end CubicHP.Machine.Stack.Positions
