module

public import SquareHP.FivePaths
public import SquareHP.AdjustmentScale

/-! Connect the simultaneous path construction to the actual flexible
    lengths and token times of the printed instance. -/
@[expose] public section
namespace SquareHP.Rails
open Draw

namespace Size
variable (s : Size)

def costBefore (outside : Fin 5 → ℕ) (i : Fin 5) :=
  ((outside i:ℤ) + fixedCost s.quarterZ s.depth i)

def Short (outside : Fin 5 → ℕ) :=
  ∀ i, outside i % 2 = 0 ∧ s.costBefore outside i ≤ s.baseLimit

theorem adjust {outside : Fin 5 → ℕ} (short : s.Short outside) (target : Fin 5 → ℤ)
    (range : ∀ i, target i % 2 = 0 ∧ s.J ≤ 2*target i ∧ target i ≤ 2*s.J) :
    ∃ n f, Five s.quarterZ s.depth n f ∧ ∀ i, (outside i:ℤ) + n i = target i := by
  have each (i : Fin 5) : ∃ k : ℕ, k ≤ s.quarterZ*s.depth ∧
      target i = s.costBefore outside i+2*(k:ℤ) := by
    obtain ⟨a,b⟩ := short i
    obtain ⟨u,v,w⟩ := range i
    apply s.adjustment _ _ b u v w
    · unfold costBefore fixedCost; omega
    unfold costBefore
    omega
  choose k h e using each
  obtain ⟨f,g⟩ := independent s.quarterZ_eq.2 s.depth_eq.2 k h
  refine ⟨_,f,g,?_⟩
  intro i
  rw [e i,costBefore]
  omega

theorem rectangle (i : Fin 5) {n f} (p : Five s.quarterZ s.depth n f) {t : ℕ} (h : t ≤ n i) :
    -s.lambdaZ < 16*(f i t).1 ∧ 16*(f i t).1 < s.lambdaZ ∧
    0 ≤ (f i t).2 ∧ (f i t).2 ≤ s.unitZ := by
  have := s.quarterZ_eq
  have := s.depth_eq
  have := p.bounds i t h
  omega

end Size

namespace Instance
variable (A : Instance)

theorem adjust_token {i k : ℕ} (h : i ∈ A.stock.T) (l : k ∈ A.stock.T)
    {outside : Fin 5 → ℕ} (short : A.s.Short outside) :
    ∃ n f, Five A.s.quarterZ A.s.depth n f ∧ ∀ r : Fin 5,
      (outside r:ℤ) + n r = A.payment i k r.val ∧
      A.plan.program.Window (10+r.val) (A.plan.leadRank (A.start i))
        (A.plan.endRank 10 (A.start i+4)) ((outside r:ℤ) + n r + A.drawCost i k r.val) := by
  have range (r : Fin 5) :
      A.payment i k r.val % 2 = 0 ∧ A.s.J ≤ 2*A.payment i k r.val ∧ A.payment i k r.val ≤ 2*A.s.J := by
    have := A.payment_range h l r.val
    omega
  obtain ⟨n,f,p,e⟩ := A.s.adjust short (fun r => A.payment i k r.val) range
  refine ⟨n,f,p,fun r => ⟨e r,?_⟩⟩
  rw [e r]
  exact A.replacement h (by omega) k

theorem adjust_plain {outside : Fin 5 → ℕ} (short : A.s.Short outside) :
    ∃ n f, Five A.s.quarterZ A.s.depth n f ∧ ∀ r, (outside r:ℤ) + n r = A.s.J := by
  obtain ⟨a,b⟩ := A.legal_J
  exact A.s.adjust short (fun _ => A.s.J) (fun _ => ⟨b,by omega,by omega⟩)

end Instance
end SquareHP.Rails
