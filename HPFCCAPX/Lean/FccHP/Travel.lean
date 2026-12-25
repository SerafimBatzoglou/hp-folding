module

public import FccHP.Window

/-! Finite paths on a face. The bound on the physical axial coordinate
2j+z is sharper than the bound obtained from j and z separately. -/
@[expose] public section
namespace FccHP.Fold.Panel

variable {w : Word} {f : Fold w} {N n i : ℕ} {z j : ℤ}
  {x y : Site} {p : ℕ → Site} (a : f.Panel N)

def Margin (N n : ℕ) (z : ℤ) := -(N : ℤ)+n ≤ z ∧ z ≤ (N : ℤ)-n

def Within (z j t k : ℤ) (i : ℕ) :=
  z-i ≤ t ∧ t ≤ z+i ∧ j-i ≤ k ∧ k ≤ j+i ∧
  2*j+z-i ≤ 2*k+t ∧ 2*k+t ≤ 2*j+z+i

theorem move (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (pair : a.Pair z j x) (o : y ∈ f.opps x) :
    ∃ t k, Within z j t k 1 ∧ a.Pair t k y := by
  rcases a.step sz sj pair o with b|⟨_,h|h⟩|⟨_,h|h⟩
  · exact ⟨z,j,by unfold Within; omega,b⟩
  · exact ⟨z+1,j,by unfold Within; omega,h.symm ▸ a.down_pair _ _⟩
  · exact ⟨z+1,j-1,by unfold Within; omega,h.symm ▸ a.down_pair _ _⟩
  · exact ⟨z-1,j,by unfold Within; omega,h.symm ▸ a.up_pair _ _⟩
  · exact ⟨z-1,j+1,by unfold Within; omega,h.symm ▸ a.up_pair _ _⟩

theorem travel (sz : Margin N n z) (sj : Margin N n j)
    (b : a.Pair z j (p 0)) (walk : f.Alternating n p) (h : i < n) :
    ∃ t k, Within z j t k i ∧ a.Pair t k (p i) := by
  induction i with
  | zero => exact ⟨z,j,by unfold Within; omega,b⟩
  | succ i ih =>
    obtain ⟨t,k,d,e⟩ := ih (by omega)
    unfold Margin at sz sj
    unfold Within at d
    obtain ⟨r,s,c,v⟩ := a.move (by omega) (by omega) e (walk i h)
    exact ⟨r,s,by unfold Within at c ⊢; omega,v⟩

end FccHP.Fold.Panel
