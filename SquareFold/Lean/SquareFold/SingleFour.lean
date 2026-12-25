module

public import SquareFold.ReturnFour

/-! For score 22 use ranks 4, 8 and 11. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem AllowedAt.edge10 {L H s t : ℕ} (h : AllowedAt 10 L H s t)
    (a : 11 ≤ L ∨ 11 ≤ H) (k : t ≤ 10) : s+t ≤ 10 := by
  by_cases ne : 0 < s
  · exact (h ne).1 a
  omega

theorem AllowedAt.first10 {L H s t : ℕ} (h : AllowedAt 10 L H s t)
    {c : ℕ} (a : 11 ≤ L+c) (r : c ≤ H) (k : c ≤ t) : s+c ≤ 10 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.2
    omega
  omega

theorem AllowedAt.second10 {L H s t : ℕ} (h : AllowedAt 10 L H s t)
    {c : ℕ} (a : 11 ≤ H+c) (r : c ≤ L) (k : c ≤ t) : s+c ≤ 10 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.1
    omega
  omega

theorem Setup.cap22 (h : Setup b T U V R) (many : 14 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 22 →
      R.card ≤ 10 ∧ (7 ≤ R.card → U.card+R.card+R.card ≤ 26) ∧
        (8 ≤ R.card → U.card+R.card+R.card ≤ if 15 ≤ V.card then 24 else 25) := by
  classical
  let i : ℕ := 4
  let j : ℕ := 8
  have j1 : 8 ≤ j := le_rfl
  have j2 : j ≤ 8 := le_rfl
  have j3 : 7 ≤ V.card+1-j := by omega
  obtain ⟨f₀,earned⟩ := pay (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 22 → R.card ≤ 10 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven 10 0 i
  obtain ⟨f₂,d⟩ := h.offerEven 10 i j
  obtain ⟨f₃,e⟩ := h.offerEven 10 j 11
  obtain ⟨f₄,g⟩ := h.offerEven 10 11 (V.card+1)
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : paid z b.sites < 22 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge10 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 11 i j (by unfold i; omega) (by omega)
  have endL := left.edge10 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first10 (c := 7) (by decide) j3 r
    have q := mid₂.second10 (c := 7) (by omega) (by omega) r
    omega
  intro r
  have q := mid₂.second10 (c := 8) (by omega) j1 (by omega)
  split
  · have p := mid₁.first10 (c := 8) (by decide) (by omega) r
    omega
  have p := mid₁.first10 (c := 7) (by decide) j3 (by omega)
  omega

end SquareFold.Swing.Window
