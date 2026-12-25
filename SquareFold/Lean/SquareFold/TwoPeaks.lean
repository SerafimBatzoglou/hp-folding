module

public import SquareFold.TightTurnScan

/-! Keep the same largest X part in both comparisons. Once its
tail is compressed, the Y side can also be compressed for any
fixed X list, including the one obtained from the first step. -/
@[expose] public section
namespace SquareFold.Large

def peakList (E P T t : ℤ) :=
  (t-1).toNat :: packed (E-P+1-t).toNat (min t (T-t)-1).toNat

namespace Parts
variable {xs ys : List ℕ} {h c E F T U : ℤ}

theorem peak_list (x : Parts xs h) (limit : PairLimit xs T)
    (e : E ≤ (xs.sum:ℤ)) (pos : 0 < xs.length) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ h ∧ E ≤ t + (xs.length-1)*min t (T-t) ∧
      ∀ V, runPairs (peakList E xs.length T t) V ≤ runPairs (peel xs) V := by
  obtain ⟨t,rs,perm,tp,th,p⟩ := x.peak_tail limit pos
  have l := perm.length_eq
  have a := perm.sum_eq
  rw [List.length_cons] at l
  rw [List.sum_cons] at a
  refine ⟨t,by omega,th,?_,?_⟩
  · have le : (xs.length:ℤ)-1 = rs.length := by omega
    rw [le]
    have := p.sum_cap
    omega
  intro V
  have row : runPairs (packed (E-xs.length+1-t).toNat
      (min (t:ℤ) (T-t)-1).toNat) V ≤ runPairs (peel rs) V := by
    rw [run_flip,run_flip (peel rs)]
    exact packed_min p.peeled_cap (by have := p.rest; omega)
  have cut : runPairs (peel xs) V = runPairs (peel (t::rs)) V :=
    ((perm.map (fun i => i-1)).map (fun i => rowMins i V)).sum_eq
  rw [cut,peakList,show ((t:ℤ)-1).toNat = t-1 by omega]
  exact Nat.add_le_add_left row _

theorem peak_both (x : Parts xs h) (y : Parts ys c) (limit : PairLimit xs T)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) (pos : 0 < xs.length) (pos' : 0 < ys.length) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ h ∧ E ≤ t + (xs.length-1)*min t (T-t) ∧
      (xs.length:ℤ)*ys.length + peakPairs E F xs.length ys.length T c t ≤ (runPairs xs ys:ℤ) ∧
      (∀ U, PairLimit ys U → ∃ i : ℤ, 1 ≤ i ∧ i ≤ c ∧ F ≤ i + (ys.length-1)*min i (U-i) ∧
        (xs.length:ℤ)*ys.length +
          runPairs (peakList E xs.length T t) (peakList F ys.length U i) ≤ (runPairs xs ys:ℤ)) := by
  obtain ⟨t,lo,hi,fit,comp⟩ := x.peak_list limit e pos
  refine ⟨t,lo,hi,fit,?_,?_⟩
  · let V := packed (F-ys.length).toNat (c-1).toNat
    have col : runPairs (peel xs) V ≤ runPairs (peel xs) (peel ys) :=
      packed_min y.peeled_cap (by have := y.rest; omega)
    have le := (comp V).trans col
    have eq : peakPairs E F xs.length ys.length T c t =
        (runPairs (peakList E xs.length T t) V:ℤ) := by
      simp only [peakPairs,minimumPairs,peakList,V,runPairs,List.map_cons,List.sum_cons,Nat.cast_add]
    rw [eq,← Nat.cast_mul]
    have := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
    omega
  intro U pair
  obtain ⟨i,s,b,fit',col⟩ := y.peak_list pair f pos'
  refine ⟨i,s,b,fit',?_⟩
  have le := col (peakList E xs.length T t)
  rw [run_flip,run_flip (peel ys)] at le
  have := le.trans (comp (peel ys))
  have := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [← Nat.cast_mul]
  omega

end Parts
end SquareFold.Large
