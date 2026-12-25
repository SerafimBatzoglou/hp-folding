module

public import SquareHP.SlabAssembly

/-! Simultaneous realization between the two innermost guard ranks.
    Exclusivity applies to all lattice sites, also on the long P runs. -/
@[expose] public section
namespace SquareHP.Rails
open Draw

structure Size.Program.MiddleRows {s : Size} (B : s.Program) (E : Finset ℕ)
    (v : Positions) (R : Regions) : Prop where
  section_at : ∀ i, i ≤ 20 → B.Section i (v i) (R i)
  exclusive : ∀ i, i ≤ 20 → ∀ j, j ≤ 20 → ∀ p, R i p → R j p → i = j
  body : ∀ l, Size.Program.Block l → ∀ k, s.InBody l k → (l = 10 → k ∉ E) →
    ∀ i, l ≤ i → i < l+4 → Adj (v i k) (v (i+1) k)

namespace Instance.Assignment
variable {A : Instance} (P : A.Assignment)

theorem middle_rows : ∃ v R, A.plan.program.MiddleRows P.sacrificed v R := by
  obtain ⟨T,V,c⟩ := P.cores
  refine ⟨A.selectTable V,A.selectSites T,fun _ hi => c.section_at hi,
    fun _ a _ b _ u w => c.separate a b u w,?_⟩
  intro l h k b w i lo hi
  obtain ⟨r,u,rfl⟩ : ∃ r, r < 4 ∧ i = l+r := ⟨i-l,by omega,by omega⟩
  rw [(A.select_program T V h u.le).1,Nat.add_assoc,
    (A.select_program T V h (show r+1 ≤ 4 by omega)).1]
  exact c.adj l h k b w r u

end Instance.Assignment
end SquareHP.Rails
