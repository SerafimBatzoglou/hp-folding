module

public import SquareHP.SweepCosts

/-! The even pass spans both gates. On an odd pass reserve the
    entire visit column, spanning the intervals on either side. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i t : ℕ} {x z : ℤ}

structure Passage (t : ℕ) (x z : ℤ) : Prop where
  route : Across x z (A.s.passY t) (P.sweepLength t x z) (P.PassRegion t)
  even : P.sweepLength t x z % 2 = 0
  bound : (P.sweepLength t x z:ℤ) ≤ 1200*((A.s.m:ℤ)+1)*A.s.unitZ

theorem passage (h : A.s.isPass t) (l : A.gateL ≤ x) (ord : x ≤ z) (r : z ≤ A.gateR)
    (a : P.cutOK t x) (b : P.cutOK t z) (u : x%2 = 0) (v : z%2 = 0) :
    P.Passage t x z := by
  obtain ⟨k,d⟩ := P.sweep_limit t l ord r
  exact ⟨P.sweep h ord a b,by omega,k⟩

theorem gate_cuts (t : ℕ) : P.cutOK t A.gateL ∧ P.cutOK t A.gateR := by
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  constructor
  · intro i m _
    have := P.gate_room m
    omega
  intro i m _
  have := P.gate_room m
  omega

theorem visit_cut (m : i ∈ A.objects) (w : P.colL i ≤ x) (e : x ≤ P.colR i) :
    P.cutOK (A.s.visitAt i) x := by
  intro j n v
  have g := P.column_gap m n (fun eq => by subst j; omega)
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  unfold colL colR at *
  omega

theorem return_sweep (h : A.s.isPass t) (u : t%2 = 0) :
    P.Passage t A.gateL A.gateR ∧ ∀ i ∈ A.objects, t ≠ A.s.visitAt i := by
  obtain ⟨ord,l,r⟩ := A.gates
  obtain ⟨a,b⟩ := P.gate_cuts t
  refine ⟨P.passage h le_rfl ord.le le_rfl a b l r,?_⟩
  intro i _
  have := A.s.odd_visit i
  omega

theorem visit_sweeps (m : i ∈ A.objects) :
    P.Passage (A.s.visitAt i) (P.colR i) A.gateR ∧
    P.Passage (A.s.visitAt i) A.gateL (P.colL i) := by
  obtain ⟨_,l,r⟩ := A.gates
  obtain ⟨a,b⟩ := P.gate_cuts (A.s.visitAt i)
  have z : 0 < A.s.unitZ := A.fixed.scale.pos
  have h := A.visit_bound m
  have w := P.col_order m
  have y := P.gate_room m
  have u := P.visit_cut m le_rfl w.le
  have v := P.visit_cut m w.le le_rfl
  have e := P.top_x_even m
  have f := A.s.lambda_fine
  exact ⟨P.passage h (by omega) (by omega) le_rfl v b (by unfold colR; omega) r,
         P.passage h le_rfl (by omega) (by omega) a u l (by unfold colL; omega)⟩

end SquareHP.Rails.Instance.Assignment
