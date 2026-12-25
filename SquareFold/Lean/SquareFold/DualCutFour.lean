module

public import SquareFold.SlotDraw

/-! At target 29, split at ranks 5, 10 and 15. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem AllowedAt.edge {L H s t : ℕ} (h : AllowedAt 14 L H s t)
    (a : 15 ≤ L ∨ 15 ≤ H) (k : t ≤ 14) : s+t ≤ 14 := by
  by_cases ne : 0 < s
  · exact (h ne).1 a
  omega

theorem AllowedAt.first {L H s t : ℕ} (h : AllowedAt 14 L H s t)
    {c : ℕ} (a : 15 ≤ L+c) (r : c ≤ H) (k : c ≤ t) : s+c ≤ 14 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.2
    omega
  omega

theorem AllowedAt.second {L H s t : ℕ} (h : AllowedAt 14 L H s t)
    {c : ℕ} (a : 15 ≤ H+c) (r : c ≤ L) (k : c ≤ t) : s+c ≤ 14 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.1
    omega
  omega

theorem Setup.cap29 (h : Setup b T U V R) (many : 19 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 29 →
      R.card ≤ 14 ∧ (10 ≤ R.card → U.card+R.card+R.card ≤ 36) ∧
        (20 ≤ V.card → 11 ≤ R.card → U.card+R.card+R.card ≤ 35) := by
  classical
  let i : ℕ := 5
  let j : ℕ := 10
  obtain ⟨f₀,earned⟩ := pay (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 29 → R.card ≤ 14 := by omega
  obtain ⟨f₁,c⟩ := h.offerAt 14 0 i
  obtain ⟨f₂,d⟩ := h.offerAt 14 i j
  obtain ⟨f₃,e⟩ := h.offerAt 14 j 15
  obtain ⟨f₄,g⟩ := h.offerAt 14 15 (V.card+1)
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : paid z b.sites < 29 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 15 i j (by decide) (by decide)
  have endL := left.edge (Or.inr (by unfold i; omega)) cap
  have right : 10 ≤ R.card → (band U V j 15).card ≤ 4 := by
    intro r
    have := mid₂.second (c := 10) (by omega) le_rfl r
    omega
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first (c := 10) le_rfl (by unfold j; omega) r
    have q := right r
    omega
  intro y r
  have p := mid₁.first (c := 11) (by decide) (by unfold j; omega) r
  have q := right (by omega)
  omega

end SquareFold.Swing.Window
