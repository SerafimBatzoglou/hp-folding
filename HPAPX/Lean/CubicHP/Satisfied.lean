module

public import CubicHP.Truth

/-! A covered special pair certifies a true literal unless the
    corresponding variable has a missing first-part position. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

theorem special_true (h : Patch.Matching (system C) M) {i : Occ l}
    (full : Whole F M (F.var i)) (a : serial (special i) ∈ M) :
    TrueAt F (assignment F M) i.1 := by
  obtain ⟨b,m⟩ := full i rfl
  have diff : F.sign i ≠ neg b := by
    intro e
    have eq := h 2 a m (by simp only [third_eq,third,e])
    cases serial.injective eq
  exact ⟨i.2,(truth h full m).trans (alternative _ _ diff).symm⟩

def missing (C : Cycle F) (M : Finset (Fin (triples l))) :=
  Finset.univ \ M.image (fun t => system C t 0)

theorem row_hit {r : Row l} (a : rows r ∉ missing C M) :
    ∃ t : Token l, serial t ∈ M ∧ first t = r := by
  have m : rows r ∈ M.image (fun t => system C t 0) := by
    simpa [missing] using a
  obtain ⟨i,b,e⟩ := Finset.mem_image.mp m
  obtain ⟨t,rfl⟩ := serial.surjective i
  exact ⟨t,b,rows.injective ((first_eq C t).symm.trans e)⟩

theorem special_hit {c : Fin l} (a : rows (.inr (c,0)) ∉ missing C M) :
    ∃ k, serial (special (c,k)) ∈ M := by
  obtain ⟨t,b,e⟩ := row_hit a
  cases t with
  | choice i _ => contradiction
  | special i =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨i.2,b⟩
  | spare i _ j => exact (fill_ne j (Prod.mk.inj (Sum.inr.inj e)).2).elim

theorem variable_hit {i : Occ l} (a : rows (.inl i) ∉ missing C M) :
    ∃ b, serial (choice i b) ∈ M := by
  obtain ⟨t,b,e⟩ := row_hit a
  cases t with
  | choice j k =>
    obtain rfl := Sum.inl.inj e
    exact ⟨k,b⟩
  | special i => contradiction
  | spare i _ j => contradiction

end CubicHP.Clause
