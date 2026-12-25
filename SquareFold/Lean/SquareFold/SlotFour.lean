module

public import SquareFold.SlotDraw

/-! Four disjoint bands suffice for each of the two strengthened caps. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem Allowed.edge {L H s t : ℕ} (h : Allowed L H s t)
    (a : 21 ≤ L ∨ 21 ≤ H) (k : t ≤ 20) : s+t ≤ 20 := by
  by_cases ne : 0 < s
  · exact (h ne).1 a
  omega

theorem Allowed.first {L H s t : ℕ} (h : Allowed L H s t)
    {c : ℕ} (a : 21 ≤ L+c) (r : c ≤ H) (k : c ≤ t) : s+c ≤ 20 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.2
    omega
  omega

theorem Allowed.second {L H s t : ℕ} (h : Allowed L H s t)
    {c : ℕ} (a : 21 ≤ H+c) (r : c ≤ L) (k : c ≤ t) : s+c ≤ 20 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.1
    omega
  omega

theorem Setup.cap (h : Setup b T U V R) (many : 21 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 41 →
      R.card ≤ 20 ∧ (28 ≤ V.card → 16 ≤ R.card → U.card+R.card+R.card ≤ 51) ∧
        (V.card = 27 → 14 ≤ R.card → U.card+R.card+R.card ≤ 52) := by
  classical
  let i := if 28 ≤ V.card then 5 else 7
  let j := if 28 ≤ V.card then 13 else 14
  obtain ⟨f₀,a⟩ := h.end_cap many
  obtain ⟨f₁,c⟩ := h.offer 0 i
  obtain ⟨f₂,d⟩ := h.offer i j
  obtain ⟨f₃,e⟩ := h.offer j 21
  obtain ⟨f₄,g⟩ := h.offer 21 (V.card+1)
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : paid z b.sites < 41 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands U V i j (by unfold i j; split <;> decide) (by unfold j; split <;> decide)
  refine ⟨cap,?_,?_⟩
  · intro y r
    have endL := left.edge (Or.inr (by unfold i; split <;> omega)) cap
    have p := mid₁.first (c := 16) (by unfold i; split <;> omega) (by unfold j; split <;> omega) r
    have q := mid₂.second (c := 13) (by omega) (by unfold j; split <;> omega) (by omega)
    omega
  intro y r
  have endL := left.edge (Or.inr (by unfold i; split <;> omega)) cap
  have p := mid₁.first (c := 14) (by unfold i; split <;> omega) (by unfold j; split <;> omega) r
  have q := mid₂.second (c := 14) (by omega) (by unfold j; split <;> omega) r
  omega

end SquareFold.Swing.Window
