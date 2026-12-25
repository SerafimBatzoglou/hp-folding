module
public import TriAPX.SpliceTime

/-! Signed cyclic time and a searchable specification of the first
vertex of minimum coordinate. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U V R : Type} {k : U → R} {x : U → Tape} {C : U → TriAPX.Circuit}

theorem Signed.residue {n : U → ℕ} {b : U → ℤ} (h : Signed k x b)
    (a : Count k x n) (p : ∀ u, 0 < n u) :
    Count k x (fun u => (b u % (n u : ℤ)).toNat) := by
  have t := h.add ((Signed.nat h.neg).mul (Signed.nat a))
  apply (t.pos.modulo a p).congr
  intro u
  have s : (1 : ℤ) ≤ n u := by have := p u; omega
  have q := Int.mul_le_mul_of_nonneg_left s (Int.natCast_nonneg (-b u).toNat)
  rw [Int.mul_one] at q
  have e : 0 ≤ b u + ((-b u).toNat : ℤ) * n u := by omega
  have r := Int.toNat_emod e (Int.natCast_nonneg (n u))
  rw [Int.add_mul_emod_self_right,Int.toNat_natCast] at r
  exact r.symm

namespace RimTime

theorem sample (h : RimTime k x C) {a : U → ℤ} (t : Signed k x a) :
    Location k x (fun u => (C u).atTime (a u)) :=
  h.get U id x _ (.refl _ _) (t.residue h.len (fun u => (C u).pos))

def low (C : TriAPX.Circuit) (g : Site → ℤ) (j : Fin C.len) :=
  ∀ i : Fin C.len, g (C.p j.val) < g (C.p i.val) ∨
    (g (C.p j.val) = g (C.p i.val) ∧ j.val ≤ i.val)

theorem firstLow (B : TriAPX.Circuit) (g : Site → ℤ) :
    ∃ j, low B g j ∧ g (B.p j.val) = (B.rim.image g).min' (B.nonempty.image g) := by
  let a := (B.rim.image g).min' (B.nonempty.image g)
  have m : ∀ i : Fin B.len, a ≤ g (B.p i.val) := fun i =>
    min'_le _ _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_range.mpr i.isLt)))
  let t := univ.filter fun j : Fin B.len => g (B.p j.val) = a
  have p : t.Nonempty := by
    obtain ⟨y,b,e⟩ := mem_image.mp (min'_mem (B.rim.image g) (B.nonempty.image g))
    obtain ⟨i,c,rfl⟩ := mem_image.mp b
    exact ⟨⟨i,mem_range.mp c⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have e := (mem_filter.mp (min'_mem t p)).2
  refine ⟨_,?_,e⟩
  intro i
  rw [e]
  rcases (m i).lt_or_eq with h|h
  · exact Or.inl h
  exact Or.inr ⟨h,min'_le t i (mem_filter.mpr ⟨mem_univ _,h.symm⟩)⟩

theorem uniqueLow {B : TriAPX.Circuit} {g : Site → ℤ} {i j : Fin B.len}
    (h : low B g j) : low B g i ↔ i = j := by
  refine ⟨fun e => Fin.ext ?_,fun e => e.symm ▸ h⟩
  have := h i
  have := e j
  omega

end RimTime
end TriAPX.Program
