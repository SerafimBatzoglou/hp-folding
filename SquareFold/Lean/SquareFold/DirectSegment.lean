module

public import SquareFold.DirectInside
public import SquareFold.SparsePieces

/-! Split the interior over mark intervals, retaining the direct
coverage for ties and large b as a separate theorem. -/
@[expose] public section
namespace SquareFold.Middle.Direct
open Sparse
variable {reject : ChargeTest} {m N L W : ℤ}

def segment (reject : ChargeTest) (m N L W : ℤ) (lo hi : ℤ) :=
  ∀ q, lo ≤ q → q ≤ hi →
    ∃ l r, l ≤ q ∧ q ≤ r ∧ inside (band reject l r) m N L W = true

theorem one {l r : ℤ} (ok : inside (band reject l r) m N L W = true) :
    segment reject m N L W l r :=
  fun _ x y => ⟨l,r,x,y,ok⟩

theorem join {l r : ℤ} (k : ℤ) (x : segment reject m N L W l k)
    (y : segment reject m N L W (k+1) r) : segment reject m N L W l r := by
  intro q h g
  by_cases p : q ≤ k
  · exact x q h p
  exact y q (by omega) g

theorem of_segment (ok : segment reject m N L W 0 64) :
    inside (band reject 0 64) m N L W = true := by
  obtain ⟨l,r,_,_,init⟩ := ok 0 (by decide) (by decide)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp init).1,between_intro fun b hb h' =>
    between_intro fun a ha ha' => ?_⟩
  have z := between (between (Bool.and_eq_true_iff.mp init).2 hb h') ha ha'
  simp only [band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  rcases z with bad|⟨⟨size,order,cap⟩,_⟩
  · exact Or.inl bad
  by_cases bad : 529 < 12*j m N L (2*W-1) b a ∨ 4*surplusCap (j m N L (2*W-1) b a) < v L (2*W-1) b a
  · exact Or.inl bad
  right
  refine ⟨⟨size,order,cap⟩,between_intro ?_⟩
  intro q lo hi
  obtain ⟨s,t,u,v',e⟩ := ok q (by omega) (by omega)
  have f := between (between (Bool.and_eq_true_iff.mp e).2 hb h') ha ha'
  simp only [band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  exact between (f.resolve_left bad).2 (max_le u (by omega)) (le_min v' (by omega))

end SquareFold.Middle.Direct
