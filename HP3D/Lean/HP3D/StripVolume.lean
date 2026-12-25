module

public import HP3D.StripMirror

/-! Settle both lists against actual H sites. The cost of the virtual levels is at most 226 plus fifty per unmatched level, in ordered units. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def retained (z : ℤ) (n : ℕ) (A : Finset Site) := spine z n ∪ A
def both (n m : ℕ) (A B : Finset Site) :=
  retained (lo n) n A ∪ mirror.carry (retained 0 m B)

variable {n m k r : ℕ} {A B : Finset Site}

theorem settle (a : n ≤ k) (b : m ≤ k) (c : k+k ≤ n+m+r)
    (h : Extra (lo n) n A) (g : Extra 0 m B) :
    mass (lo n) n A + mass 0 m B ≤ volume (both n m A B) + 226 + 50*r := by
  let D := A ∪ mirror.carry B
  let W := pad (lo k) k
  have i : Disjoint D W := disjoint_union_left.mpr ⟨h.off ..,reflected_off g ..⟩
  have u : fixed n m ⊆ W := actual a b
  have t : both n m A B = D ∪ fixed n m := by
    unfold D both fixed retained Frame.carry
    rw [image_union]
    ext x
    simp only [mem_union]
    tauto
  have j : D ∪ fixed n m ⊆ D ∪ W := union_subset_union (Subset.refl _) u
  have q := Missing.deletion j (empty_subset _) (empty_subset _)
    (fun x e => (notMem_empty x e).elim)
  rw [card_union_of_disjoint i,card_union_of_disjoint (i.mono_right u),fixed_size,
    volume_union i,← t] at q
  have w := pad_size (lo k) k
  have l : pad (lo n) n ⊆ W := pad_grows (by unfold lo; omega) (by unfold lo; omega)
  have x := links_mono (Subset.refl A) l
  have y := links_mono (Subset.refl (mirror.carry B)) (covers b)
  rw [Frame.count] at y
  have p : volume (mirror.carry B) = volume B := mirror.count B B
  have f : volume D = volume A + volume B + 2*links A (mirror.carry B) := by
    unfold D
    rw [volume_union (oppose h g),p]
  have e : links D W = links A W + links (mirror.carry B) W := links_union (oppose h g) W
  rw [e,f] at q
  unfold mass
  unfold W at *
  omega

theorem balance (a : n ≤ m+r) (b : m ≤ n+r)
    (h : Extra (lo n) n A) (g : Extra 0 m B) :
    mass (lo n) n A + mass 0 m B ≤ volume (both n m A B) + 226 + 50*r :=
  settle (le_max_left n m) (le_max_right n m) (by omega) h g

end

end HP3D.Profile.Runs.Strip
