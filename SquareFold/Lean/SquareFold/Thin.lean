module

public import SquareFold.BinWitness

/-! When there are at least 17 Y midpoints and all trials score
below 26, a group with eight centers leaves at most four in its partner. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP SquareFold.Units
open Sites (Board)

def Thin (r s : ℕ) :=
  r ≤ 12 ∧ s ≤ 12 ∧ (r ≤ 7 ∨ s ≤ 4) ∧ (s ≤ 7 ∨ r ≤ 4)

theorem Thin.rev {r s : ℕ} (h : Thin r s) : Thin s r :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Thin.mono {r s r' s' : ℕ} (h : Thin r s) (a : r' ≤ r) (b : s' ≤ s) : Thin r' s' := by
  unfold Thin at *
  omega

theorem thin_of_six {u v r s : ℕ} (many : 17 ≤ u+v)
    (a : 2*(min u (r+s):ℤ) < 26) (c : 2*(min v (s+r):ℤ) < 26)
    (d : 2*(min r (v+u):ℤ) < 26) (e : 2*(min s (u+v):ℤ) < 26)
    (one : 2*((min u s:ℤ) + min (r:ℤ) v) < 26)
    (two : 2*((min r u:ℤ) + min (v:ℤ) s) < 26) : Thin r s := by
  unfold Thin
  omega

variable {w : Word} {b : Board w} {i : Bool} {T A B C D U V : Finset ℤ}

theorem Four.thin (h : Four b i T A B C D) :
    ∃ f : Fold w, paid f b.sites < 26 → 17 ≤ A.card+C.card → Thin B.card D.card := by
  classical
  obtain ⟨f₀,a⟩ := h.single
  obtain ⟨f₁,d⟩ := h.rotate.single
  obtain ⟨f₂,c⟩ := h.rotate.rotate.single
  obtain ⟨f₃,e⟩ := h.rotate.rotate.rotate.single
  obtain ⟨f₄,one⟩ := h.mixed
  obtain ⟨f₅,two⟩ := h.rotate.mixed
  simp only [shift_card] at d c e two
  simp only [Nat.cast_min] at one two
  let F : Finset (Fold w) := {f₀,f₁,f₂,f₃,f₄,f₅}
  obtain ⟨f,_,best⟩ := Finset.exists_max_image F (fun z => paid z b.sites) ⟨f₀,by simp [F]⟩
  refine ⟨f,fun low large => ?_⟩
  have top (g : Fold w) (m : g ∈ F) : (paid g b.sites:ℤ) < 26 :=
    lt_of_le_of_lt (Int.ofNat_le.mpr (best g m)) (by omega)
  exact thin_of_six large (a.trans_lt (top _ (by simp [F]))) (c.trans_lt (top _ (by simp [F])))
    (d.trans_lt (top _ (by simp [F]))) (e.trans_lt (top _ (by simp [F])))
    (one.trans_lt (top _ (by simp [F]))) (two.trans_lt (top _ (by simp [F])))

theorem thin_blocks (t : Tight b.n T) (a : Group b T false V) (c : Group b T true U)
    (u v : ℤ)
    (f : Before (front (V.image (roll b.n u)) v) (front (U.image (roll b.n u)) v))
    (g : Before (back (V.image (roll b.n u)) v) (back (U.image (roll b.n u)) v)) :
    ∃ z : Fold w, paid z b.sites < 26 → 17 ≤ V.card →
      Thin (front (U.image (roll b.n u)) v).card (back (U.image (roll b.n u)) v).card := by
  let X := U.image (roll b.n u)
  let Y := V.image (roll b.n u)
  have h : Four b false (T.image (roll b.n u)) (front Y v) (front X v) (back Y v) (back X v) :=
    ⟨t.rolled u b.even,(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),f,split_at _ _ _,split_at _ _ _,
     split_at _ _ _,split_at _ _ _,g⟩
  have z := h.thin
  rw [split_card] at z
  unfold Y at z
  rw [t.roll_card b.pos a.1] at z
  exact z

end SquareFold.Swing
