module

public import SquareFold.Collect
public import SquareFold.Slide

/-! Exact rung prices in the ordinary link, slide and switch recurrence. -/
@[expose] public section
namespace SquareFold.Rung.Layer
open SquareHP

variable {d e n R : ℤ} {F I G J : Prop} {M : ℤ → Prop}

theorem pays_right (p : Layer d e 1 1 F I G J) (room : d+e < R) (outer : R < n)
    (ld : 2 ≤ d) (re : 2 ≤ e) (v : M R) (left : M d) (right : M (R-e)) :
    p.Pays n R M (1+point (R-d-e)) := by
  have b : p.Earn n R M (d,R) := by
    refine ⟨?_,?_,Or.inl (show 0 < d by omega),left,v,?_,?_,?_⟩
    · unfold onArms; dsimp only; omega
    · unfold onArms; dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [p.left_place _ le_rfl,p.right_place room (by omega),sub_self]
      exact bonus_right p
  apply p.finish_layer room outer left right {(d,R)} (by simpa using b)
  simp only [Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem pays_left (p : Layer d e 1 (-1) F I G J) (room : d+e < R) (outer : R < n)
    (ld : 2 ≤ d) (re : 2 ≤ e) (u : M 0) (left : M d) (right : M (R-e)) :
    p.Pays n R M (1+point (R-d-e)) := by
  have b : p.Earn n R M (0,R-e) := by
    refine ⟨?_,?_,Or.inr (show R-e < R by omega),u,right,?_,?_,?_⟩
    · unfold onArms; dsimp only; omega
    · unfold onArms; dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [p.left_place _ (by omega),p.right_place room le_rfl,show R-(R-e)=e by omega]
      exact bonus_left p
  apply p.finish_layer room outer left right {(0,R-e)} (by simpa using b)
  simp only [Finset.mem_singleton,Prod.mk.injEq]
  omega

def extras (d e R : ℤ) : Finset (ℤ × ℤ) :=
  (if 1 < d then {(0,d)} else ∅) ∪ (if 1 < e then {(R-e,R)} else ∅)

theorem extras_size (room : d+e < R) (hd : 0 < d) :
    (extras d e R).card = point d + point e := by
  have neq : (0,d) ≠ (R-e,R) := by rw [Ne,Prod.mk.injEq]; omega
  unfold extras point
  split_ifs <;> simp [neq]

theorem pays_switch (p : Layer d e 1 0 F I G J) (room : d+e < R) (outer : R < n)
    (u : M 0) (v : M R) (left : M d) (right : M (R-e)) :
    p.Pays n R M (point d + point e + point (R-d-e)) := by
  have hd := p.left.span
  have he := p.right.span
  rw [← extras_size room hd]
  apply p.finish_layer room outer left right
  · intro z hz
    apply Finset.mem_union.mp at hz
    rcases hz with l|r
    · split at l
      · obtain rfl := Finset.mem_singleton.mp l
        refine ⟨?_,?_,Or.inr (show d < R by omega),u,left,?_,?_,?_⟩
        · unfold onArms; dsimp only; omega
        · unfold onArms; dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only
          rw [p.left_place _ hd.le,p.left_place _ le_rfl]
          exact (bonus_switch p).1
      simp at l
    · split at r
      · obtain rfl := Finset.mem_singleton.mp r
        refine ⟨?_,?_,Or.inl (show 0 < R-e by omega),right,v,?_,?_,?_⟩
        · unfold onArms; dsimp only; omega
        · unfold onArms; dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only
          rw [p.right_place room le_rfl,p.right_place room (by omega),sub_self,
            show R-(R-e)=e by omega]
          exact adj_symm (bonus_switch p).2
      simp at r
  · unfold extras
    split_ifs <;> simp [Prod.mk.injEq] <;> omega

end SquareFold.Rung.Layer
