module

public import SquareFold.SlotDraw

/-! At scores 33 and 34, keep the even bound for each offer.
Use the 12th midpoint instead of the 11th when y reaches 23. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ}

theorem AllowedAt.edge16 {L H s t : ℕ} (h : AllowedAt 16 L H s t)
    (a : 17 ≤ L ∨ 17 ≤ H) (k : t ≤ 16) : s+t ≤ 16 := by
  by_cases ne : 0 < s
  · exact (h ne).1 a
  omega

theorem AllowedAt.first16 {L H s t : ℕ} (h : AllowedAt 16 L H s t)
    {c : ℕ} (a : 17 ≤ L+c) (r : c ≤ H) (k : c ≤ t) : s+c ≤ 16 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.2
    omega
  omega

theorem AllowedAt.second16 {L H s t : ℕ} (h : AllowedAt 16 L H s t)
    {c : ℕ} (a : 17 ≤ H+c) (r : c ≤ L) (k : c ≤ t) : s+c ≤ 16 ∨ s = 0 := by
  by_cases ne : 0 < s
  · have := (h ne).2.1
    omega
  omega

theorem Setup.offerEven (h : Setup b T U V R) (k i j : ℕ) :
    ∃ f : Fold w, paid f b.sites < 2*k+2 →
      AllowedAt k i (V.card+1-j) (band U V i j).card R.card := by
  classical
  by_cases ne : (band U V i j).Nonempty
  case neg => exact ⟨line w,fun _ p => (ne (Finset.card_pos.mp p)).elim⟩
  obtain ⟨L,H,q,l,r⟩ := h.ordered ne
  obtain ⟨f₁,a⟩ := q.single
  obtain ⟨f₂,c⟩ := q.rotate.rotate.single
  obtain ⟨f₃,d⟩ := q.mixed
  obtain ⟨f₄,e⟩ := q.rotate.mixed
  simp only [shift_card] at c e
  let F : Finset (Fold w) := {f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₁,by simp [F]⟩
  refine ⟨f,fun low _ => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : (paid z b.sites:ℤ) < 2*k+2 :=
    by have := mx z m; omega
  have one := a.trans_lt (top _ (by simp [F]))
  have two := c.trans_lt (top _ (by simp [F]))
  have three := d.trans_lt (top _ (by simp [F]))
  have four := e.trans_lt (top _ (by simp [F]))
  refine ⟨?_,?_,?_⟩
  · omega
  · have g := Nat.add_le_add (min_le_min l (le_refl R.card))
      (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl (band U V i j).card))
    omega
  have g := Nat.add_le_add (min_le_min l (le_refl (band U V i j).card))
    (min_le_min (show V.card+1-j ≤ H.card by omega) (le_refl R.card))
  omega

theorem Setup.cap34 (h : Setup b T U V R) (many : 22 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 34 →
      R.card ≤ 16 ∧ (11 ≤ R.card → U.card+R.card+R.card ≤ 42) ∧
        (12 ≤ R.card → U.card+R.card+R.card ≤ if 23 ≤ V.card then 40 else 41) := by
  classical
  let i : ℕ := 6
  let j := if 23 ≤ V.card then 12 else 11
  have j1 : 11 ≤ j := by unfold j; split <;> decide
  have j2 : j ≤ 12 := by unfold j; split <;> decide
  have j3 : 12 ≤ V.card+1-j := by unfold j; split <;> omega
  obtain ⟨f₀,earned⟩ := pay (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at earned
  have a : paid f₀ b.sites < 34 → R.card ≤ 16 := by omega
  obtain ⟨f₁,c⟩ := h.offerEven 16 0 i
  obtain ⟨f₂,d⟩ := h.offerEven 16 i j
  obtain ⟨f₃,e⟩ := h.offerEven 16 j 17
  obtain ⟨f₄,g⟩ := h.offerEven 16 17 (V.card+1)
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄}
  obtain ⟨f,_,mx⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low => ?_⟩
  have top (z : Fold w) (m : z ∈ F) : paid z b.sites < 34 := (mx z m).trans_lt low
  have cap := a (top _ (by simp [F]))
  have endR := (g (top _ (by simp [F]))).edge16 (Or.inl le_rfl) cap
  have left := c (top _ (by simp [F]))
  have mid₁ := d (top _ (by simp [F]))
  have mid₂ := e (top _ (by simp [F]))
  have sum := bands_at U V 17 i j (by unfold i; omega) (by omega)
  have endL := left.edge16 (Or.inr (by unfold i; omega)) cap
  refine ⟨cap,?_,?_⟩
  · intro r
    have p := mid₁.first16 (c := 11) le_rfl (by omega) r
    have q := mid₂.second16 (c := 11) (by omega) j1 r
    omega
  intro r
  have p := mid₁.first16 (c := 12) (by decide) j3 r
  have q := mid₂.second16 (c := j) (by omega) le_rfl (by omega)
  unfold j at *
  split_ifs at * <;> omega

end SquareFold.Swing.Window
