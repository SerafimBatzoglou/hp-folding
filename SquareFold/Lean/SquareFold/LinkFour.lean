module

public import SquareFold.ReturnFour

/-! Split at ranks 5, 9 and 13. Use the larger right arc at y ≥ 18. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem AllowedAt.edge12 {L H s t : ℕ} (h : AllowedAt 12 L H s t)
    (a : 13 ≤ L ∨ 13 ≤ H) (k : t ≤ 12) : s+t ≤ 12 := by
  by_cases ne : 0 < s
  · exact (h ne).1 a
  omega

theorem AllowedAt.first12 {L H s t : ℕ} (h : AllowedAt 12 L H s t)
    {c : ℕ} (a : 13 ≤ L+c) (r : c ≤ H) (k : c ≤ t) : s+c ≤ 12 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.2
    omega
  omega

theorem AllowedAt.second12 {L H s t : ℕ} (h : AllowedAt 12 L H s t)
    {c : ℕ} (a : 13 ≤ H+c) (r : c ≤ L) (k : c ≤ t) : s+c ≤ 12 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.1
    omega
  omega

theorem Setup.cap26 (h : Setup b T U V R) (many : 17 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 26 →
      R.card ≤ 12 ∧ (9 ≤ R.card → U.card+R.card+R.card ≤ 30) ∧
        (10 ≤ R.card → U.card+R.card+R.card ≤ if 18 ≤ V.card then 29 else 30) := by
  classical
  let i : ℕ := 5
  let j : ℕ := 9
  have j1 : 9 ≤ j := le_rfl
  have j2 : j ≤ 9 := le_rfl
  have j3 : 9 ≤ V.card+1-j := by omega
  obtain ⟨f₀,earned⟩ := pay (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 26 → R.card ≤ 12 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven 12 0 i
  obtain ⟨f₂,d⟩ := h.offerEven 12 i j
  obtain ⟨f₃,e⟩ := h.offerEven 12 j 13
  obtain ⟨f₄,g⟩ := h.offerEven 12 13 (V.card+1)
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : paid z b.sites < 26 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge12 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 13 i j (by unfold i; omega) (by omega)
  have endL := left.edge12 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first12 (c := 9) (by decide) j3 r
    have q := mid₂.second12 (c := 9) (by omega) j1 r
    omega
  intro r
  have q := mid₂.second12 (c := 9) (by omega) j1 (by omega)
  split
  · have p := mid₁.first12 (c := 10) (by decide) (by omega) r
    omega
  have p := mid₁.first12 (c := 9) (by decide) j3 (by omega)
  omega

end SquareFold.Swing.Window
