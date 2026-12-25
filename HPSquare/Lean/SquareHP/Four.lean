module

public import SquareHP.Quadrant
public import Mathlib.Data.Fintype.Card

/-! Each of four disjoint regions must fill a different signed square. -/
@[expose] public section
namespace SquareHP.Quadrant
variable {z d : ℤ} {p : Site}

theorem permutation {T : Signs → Set Site} {D : Signs → Box}
    (pos : 0 < d) (wide : 400*d ≤ z)
    (pair : ∀ a b, a ≠ b → Disjoint (T a) (T b))
    (F : ∀ a, (D a).Filled (T a) z d) (N : ∀ a, (D a).Near p d) :
    ∃ e : Signs ≃ Signs, ∀ a, Assigned (D a) p z d (e a) := by
  choose s hit using fun a => finds pos wide (F a) (N a)
  have same (a b : Signs) (h : (D a).Trim (2*d) (probe p d (s b))) : a = b := by
    by_contra ne
    exact Set.disjoint_left.mp (pair a b ne) ((F a).full _ h) ((F b).full _ (hit b))
  have inj : Function.Injective s := by
    intro a b eq
    apply same
    rw [← eq]
    exact hit a
  have onto := Finite.surjective_of_injective inj
  refine ⟨Equiv.ofBijective s ⟨inj,onto⟩,fun a => assign pos (F a) (hit a) ?_⟩
  intro r mem
  obtain ⟨b,rfl⟩ := onto r
  exact congrArg s (same a b mem).symm

def Four (A : Set Site) (p : Site) (z d : ℤ) :=
  ∀ s x, Square s p z d x → x ∈ A

theorem covers {T : Signs → Set Site} {D : Signs → Box}
    (e : Signs ≃ Signs) (F : ∀ a, (D a).Filled (T a) z d)
    (assignments : ∀ a, Assigned (D a) p z d (e a)) :
    Four (⋃ a, T a) p z d := by
  intro s x h
  obtain ⟨a,rfl⟩ := e.surjective s
  exact Set.mem_iUnion.mpr ⟨a,(F a).full _ ((assignments a).square _ h)⟩

end SquareHP.Quadrant
