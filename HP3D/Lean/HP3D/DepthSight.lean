module

public import HP3D.DepthExpected

/-! Shifted site indicators. The mean over translations is the fraction of occupied posts in a window, enumerated in reverse order. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

def mark (l : List Post) (i x : ℕ) : ℝ :=
  if ∃ p, l[x]?=some p ∧ p.has i then 1 else 0

def sight (l : List Post) (i : ℕ) (x : ℤ) {s : ℕ} (a : Fin s) :=
  mark l i (x-1-a.val).toNat

theorem mark_total (l : List Post) (i : ℕ) :
    (∑ x ∈ range l.length, mark l i x)=(layer l i:ℝ) := by
  induction l with
  | nil => simp [layer]
  | cons p l ih =>
    rw [List.length_cons,sum_range_succ']
    have h : ∀ x, mark (p::l) i (x+1) = mark l i x := fun _ => rfl
    simp_rw [h]
    rw [ih]
    simp [layer,mark,List.countP_cons]

theorem sight_total (l : List Post) (i : ℕ) {x : ℤ} {s : ℕ}
    (a : (s:ℤ) ≤ x) (b : x ≤ l.length) :
    expect (sight l i x (s:=s)) = (countAt l (x-s).toNat s i:ℝ)/s := by
  let t := (x-s).toNat
  let v := (l.drop t).take s
  have y : v.length=s := by simp [v,t]; omega
  rw [expect,Fintype.card_fin,countAt,← mark_total]
  congr 1
  change (∑ j : Fin s, sight l i x j) = ∑ r ∈ range v.length, mark v i r
  rw [y,← Fin.sum_univ_eq_sum_range]
  refine sum_bij (fun j _ => j.rev) (fun _ _ => mem_univ _)
    (fun j _ k _ h => Fin.rev_injective h)
    (fun j _ => ⟨j.rev,mem_univ _,Fin.rev_rev j⟩) ?_
  intro j _
  simp only [sight,mark,v,List.getElem?_take,j.rev.isLt,ite_true,List.getElem?_drop]
  rw [show (x-1-j.val).toNat=t+j.rev.val by unfold t; simp [Fin.val_rev]; omega]

theorem sight_nonneg (l : List Post) (i : ℕ) (x : ℤ) {s : ℕ} (a : Fin s) :
    0 ≤ sight l i x a := by unfold sight mark; split <;> norm_num

end

end HP3D.Profile.Runs.Depth
