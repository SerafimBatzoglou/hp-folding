module

public import SquareFold.CountBill

/-! Concentrate all but one largest part after peeling. At a fixed
maximum the pair bound is an ordinary uniform cap on the tail. -/
@[expose] public section
namespace SquareFold.Large

def PairLimit (xs : List ℕ) (T : ℤ) :=
  xs.Pairwise fun (i j : ℕ) => (i:ℤ)+j ≤ T

def peakPairs (E F P Q T c t : ℤ) : ℤ :=
  let h := min t (T-t)
  let y := packed (F-Q).toNat (c-1).toNat
  (rowMins (t-1).toNat y:ℤ) + minimumPairs (E-P+1-t) (F-Q) (h-1) (c-1)

namespace Parts
variable {xs ys : List ℕ} {h c E F T : ℤ}

theorem peak_tail (x : Parts xs h) (limit : PairLimit xs T) (pos : 0 < xs.length) :
    ∃ (t : ℕ) (rs : List ℕ), xs.Perm (t::rs) ∧ 0 < t ∧ (t:ℤ) ≤ h ∧
      Parts rs (min (t:ℤ) (T-t)) := by
  have ne : xs.toFinset.Nonempty := by
    cases xs with
    | nil => simp at pos
    | cons a b => exact ⟨a,by simp⟩
  obtain ⟨t,m,top⟩ := Finset.exists_max_image _ id ne
  have i := List.mem_toFinset.mp m
  have perm := List.perm_cons_erase i
  have pair := List.pairwise_cons.mp (List.Pairwise.perm limit perm (by
    intro a b v
    omega))
  refine ⟨t,_,perm,x.pos t i,x.cap t i,fun j a => x.pos j (List.mem_of_mem_erase a),?_⟩
  intro j a
  have k : j ≤ t := top j (List.mem_toFinset.mpr (List.mem_of_mem_erase a))
  have := pair.1 j a
  omega

theorem peak_minimum (x : Parts xs h) (y : Parts ys c) (limit : PairLimit xs T)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ)) (pos : 0 < xs.length) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ h ∧ E ≤ t + (xs.length-1)*min t (T-t) ∧
      (xs.length:ℤ)*ys.length + peakPairs E F xs.length ys.length T c t
        ≤ (runPairs xs ys:ℤ) := by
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
  let V := packed (F-ys.length).toNat (c-1).toNat
  have col : runPairs (peel (t::rs)) V ≤ runPairs (peel (t::rs)) (peel ys) :=
    packed_min y.peeled_cap (by have := y.rest; omega)
  have row : runPairs (packed (E-xs.length+1-t).toNat
      (min (t:ℤ) (T-t)-1).toNat) V ≤ runPairs (peel rs) V := by
    rw [run_flip,run_flip (peel rs)]
    exact packed_min p.peeled_cap (by have := p.rest; omega)
  have cut : runPairs (peel xs) (peel ys) = runPairs (peel (t::rs)) (peel ys) :=
    ((perm.map (fun i => i-1)).map (fun i => rowMins i (peel ys))).sum_eq
  have strip := (x.raising (le_max_left h c)).strip (y.raising (le_max_right h c))
  rw [cut] at strip
  rw [show runPairs (peel (t::rs)) V = rowMins (t-1) V + runPairs (peel rs) V by
    simp only [peel,runPairs,List.map_cons,List.sum_cons]] at col
  rw [← Nat.cast_mul]
  unfold peakPairs minimumPairs
  dsimp only
  rw [show ((t:ℤ)-1).toNat = t-1 by omega]
  unfold V at col row
  omega

end Parts
end SquareFold.Large
