module

public import SquareFold.SiteApproach

/-! Peel the last pair off a nonempty initial segment of a cut.
The rank test uses the whole cut, including the erased suffix. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def Earliest (s t : Finset ℤ) (k : ℤ) (q : ℤ × ℤ) :=
  ∀ p, Belongs s t k p → rx s t k q ≤ rx s t k p

def Latest (s t : Finset ℤ) (k : ℤ) (q : ℤ × ℤ) :=
  ∀ p, Belongs s t k p → rx s t k p ≤ rx s t k q

structure Prefix (s t : Finset ℤ) (k : ℤ) (U : Finset (ℤ × ℤ)) (q : ℤ × ℤ) : Prop where
  mem : q ∈ U
  sub : ∀ p ∈ U, Belongs s t k p
  top : ∀ p ∈ U, rx s t k p ≤ rx s t k q
  lower : ∀ p, Belongs s t k p → rx s t k p < rx s t k q → p ∈ U

variable {s t : Finset ℤ} {k : ℤ} {p q : ℤ × ℤ} {U : Finset (ℤ × ℤ)}
  {n : ℤ} {P : ℤ → Prop}

namespace Prefix

theorem last (h : Prefix s t k U q) : Belongs s t k q := h.sub q h.mem

theorem first (h : Prefix s t k U q) (e : U.erase q = ∅) : Earliest s t k q := by
  intro p i
  apply le_of_not_gt
  intro lt
  have a : p ≠ q := fun v => lt.ne (congrArg _ v)
  have m := Finset.mem_erase.mpr ⟨a,h.lower p i lt⟩
  rw [e] at m
  exact Finset.notMem_empty _ m

theorem peel (h : Prefix s t k U q) (f : Frame s t n P) (e : (U.erase q).Nonempty) :
    ∃ p, Prefix s t k (U.erase q) p ∧ Adjacent s t k p q := by
  obtain ⟨p,m,maximal⟩ := Finset.exists_max_image (U.erase q) (rx s t k) e
  obtain ⟨ne,u⟩ := Finset.mem_erase.mp m
  have i := h.sub p u
  have lt := (h.top p u).lt_of_ne (fun v => ne (i.inj h.last f v))
  have below : ∀ r, Belongs s t k r → rx s t k r < rx s t k q → r ∈ U.erase q :=
    fun r j l => Finset.mem_erase.mpr ⟨fun v => l.ne (congrArg _ v),h.lower r j l⟩
  exact ⟨p,⟨m,fun r j => h.sub r (Finset.mem_erase.mp j).2,maximal,
    fun r j l => below r j (l.trans lt)⟩,⟨i,h.last,lt,
    fun r j l u => l.not_ge (maximal r (below r j u))⟩⟩

theorem full (e : (fiber s t k).Nonempty) :
    ∃ p, Prefix s t k (fiber s t k) p ∧ Latest s t k p := by
  obtain ⟨p,m,maximal⟩ := Finset.exists_max_image _ (rx s t k) e
  exact ⟨p,⟨m,fun _ i => mem_fiber.mp i,maximal,fun _ i _ => mem_fiber.mpr i⟩,
    fun r j => maximal r (mem_fiber.mpr j)⟩

end Prefix
end SquareFold.Sites
