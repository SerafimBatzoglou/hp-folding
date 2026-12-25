module

public import HP3D.SkewMask

/-! Read the window of holes from right to left as the initial column varies uniformly over the permitted integral shifts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def mark (l : List Bool) (x : ℕ) : ℝ := if l[x]?=some true then 1 else 0

def sight (l : List Bool) (x : ℤ) {s : ℕ} (a : Fin s) :=
  mark l (x-1-a.val).toNat

theorem mark_total (l : List Bool) :
    (∑ x ∈ range l.length, mark l x)=(holes l:ℝ) := by
  induction l with
  | nil => simp [holes]
  | cons p l ih =>
    rw [List.length_cons,sum_range_succ']
    have h : ∀ x, mark (p::l) (x+1) = mark l x := fun _ => rfl
    simp_rw [h]
    rw [ih,holes_cons]
    cases p <;> simp [mark,add_comm]

theorem sight_total (l : List Bool) {x : ℤ} {s : ℕ}
    (a : (s:ℤ) ≤ x) (b : x ≤ l.length) :
    expect (sight l x (s:=s)) = (countAt l (x-s).toNat s:ℝ)/s := by
  let t := (x-s).toNat
  let v := (l.drop t).take s
  have y : v.length=s := by simp [v,t]; omega
  rw [expect,Fintype.card_fin,countAt,← mark_total]
  congr 1
  change (∑ j : Fin s, sight l x j) = ∑ r ∈ range v.length, mark v r
  rw [y,← Fin.sum_univ_eq_sum_range]
  refine sum_bij (fun j _ => j.rev) (fun _ _ => mem_univ _)
    (fun j _ k _ h => Fin.rev_injective h)
    (fun j _ => ⟨j.rev,mem_univ _,Fin.rev_rev j⟩) ?_
  intro j _
  simp only [sight,mark,v,List.getElem?_take,j.rev.isLt,ite_true,List.getElem?_drop]
  rw [show (x-1-j.val).toNat=t+j.rev.val by unfold t; simp [Fin.val_rev]; omega]

variable {ι : Type} {s : ℕ} {p δ : ℝ} {l : List Bool}

def shifted (l : List Bool) (z L : ℤ) (i : ι) (a : ι → Fin s) :=
  mask l z (L+1+(a i).val)

theorem visible [NeZero s] (h : Frequent p δ s l) (i : ι)
    {X : ℤ} (u : (s:ℤ) ≤ X) (v : X ≤ l.length) (z L : ℤ) :
    Depth.Visible δ p i (shifted (s:=s) l z L i) (site (foot z (L+X) 1)) := by
  refine ⟨sight l X,?_,?_⟩
  · have e := h (X-s).toNat (by omega)
    rw [sight_total _ u v,← sub_le_iff_le_add,
      le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s) : (0:ℝ) < s)]
    linarith only [e]
  intro a
  unfold sight mark
  split
  · rename_i g
    refine .inr ⟨rfl,mem_mask.mpr ⟨_,by omega,g,?_⟩⟩
    rw [show L+1+((a i).val:ℤ)+↑(X-1-(a i).val).toNat=L+X by omega]
  exact .inl rfl

end

end HP3D.Profile.Runs.Skew
