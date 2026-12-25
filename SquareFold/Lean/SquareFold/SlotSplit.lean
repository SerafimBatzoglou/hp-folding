module

public import SquareFold.SlotScan

/-! Split the largest tables by Y unit count to bound memory
per kernel reduction. -/
@[expose] public section
namespace SquareFold.Middle.SlotScan

def row (q b : ℤ) :=
  allBetween (Scan.start 57 58 57 81 b) (min 58 (last 57 81 b))
    (Sparse.band (slots 41) q q 57 58 57 81 b)

theorem split (q : ℤ) (a : row q 29 = true) (b : row q 30 = true)
    (c : allBetween 31 40 (row q) = true) :
    Sparse.segment (slots 41) 57 58 57 81 q q := by
  apply Sparse.one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,between_intro fun n low high => ?_⟩
  change row q n = true
  rcases (show n = 29 ∨ n = 30 ∨ 31 ≤ n by omega) with rfl|rfl|h
  · exact a
  · exact b
  exact between c h (by omega)

def guarded (lo hi : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  decide (r < lo ∨ (0 < hi ∧ hi < r)) || slots 41 q x y k B H M l r E F

def part (q b lo hi : ℤ) :=
  allBetween (Scan.start 57 58 57 81 b) (min 58 (last 57 81 b))
    (Sparse.band (guarded lo hi) q q 57 58 57 81 b)

private theorem unguard (q b : ℤ)
    (h : ∀ r, 0 ≤ r → ∃ i j, i ≤ r ∧ (0 < j → r ≤ j) ∧ part q b i j = true) :
    row q b = true := by
  apply between_intro
  intro a low high
  obtain ⟨i,j,_,_,p⟩ := h 0 (by decide)
  have z := between p low high
  simp only [Sparse.band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  by_cases k : 529 < 12*SquareFold.Middle.j 57 58 57 81 b a ∨
      4*surplusCap (SquareFold.Middle.j 57 58 57 81 b a) < v 57 81 b a
  · exact Or.inl k
  rcases z with bad|⟨req,rows⟩
  · exact Or.inl bad
  right
  refine ⟨req,between_intro fun u lu hu => ?_⟩
  have line := between rows lu hu
  simp only [Sparse.chargeRow,Bool.or_eq_true,Bool.and_eq_true] at line ⊢
  by_cases o : unequalRow 57 58 57 81 b a (SquareFold.Middle.j 57 58 57 81 b a) u = true
  · exact Or.inl o
  rcases line with bad|⟨size,_⟩
  · exact Or.inl bad
  right
  refine ⟨size,between_intro fun r lr hr => ?_⟩
  obtain ⟨l,t,lt,rt,ok⟩ := h r lr
  have a' := between ok low high
  simp only [Sparse.band,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a'
  have z' := between (a'.resolve_left k).2 lu hu
  simp only [Sparse.chargeRow,Bool.or_eq_true,Bool.and_eq_true] at z'
  have n := between (z'.resolve_left o).2 lr hr
  rw [Bool.or_eq_true] at n ⊢
  rcases n with bad|good
  · exact Or.inl bad
  right
  apply between_intro
  intro z p q
  have y := between good p q
  simp only [guarded,Bool.or_eq_true,decide_eq_true_eq] at y
  exact y.resolve_left (by omega)

theorem per_row (q b : ℤ) (a : part q b 0 4 = true)
    (c : part q b 5 6 = true) (d : part q b 7 8 = true) (e : part q b 9 0 = true) :
    row q b = true := by
  apply unguard
  intro r p
  by_cases k : r ≤ 4
  · exact ⟨_,_,p,fun _ => k,a⟩
  by_cases j : r ≤ 6
  · exact ⟨5,6,by omega,by omega,c⟩
  by_cases l : r ≤ 8
  · exact ⟨7,8,by omega,by omega,d⟩
  exact ⟨9,0,by omega,by omega,e⟩

end SquareFold.Middle.SlotScan
