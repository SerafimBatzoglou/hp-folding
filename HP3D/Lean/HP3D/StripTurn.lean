module

public import HP3D.StripArms

/-! Interchanging x and z preserves FCC steps, ordered volume and the number of straight segments. This makes the two exterior arms into bridge endpoints. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Turn
def cellMap (p : Cell) := pt (p 2) (p 1) (p 0)
def swap (v : Site) : Site := (v.2.1,v.1,v.2.2)

theorem inject : Function.Injective swap :=
  Function.LeftInverse.injective (show Function.LeftInverse swap swap from fun _ => rfl)

theorem coord (p : Cell) : site (cellMap p) = swap (site p) := by
  ext <;> simp [swap,site,cellMap] <;> omega

theorem diff (x y : Site) : swap x-swap y = swap (x-y) := rfl

theorem adj (x y : Site) : Adj (swap x) (swap y) ↔ Adj x y := by
  have h : ∀ v ∈ dirs, swap v ∈ dirs := by decide +kernel
  exact ⟨fun e => h _ e,fun e => h _ e⟩

theorem count (A : Finset Site) : volume (A.image swap) = volume A := by
  change links (A.image swap) (A.image swap) = links A A
  simp only [links_sum,sum_image inject.injOn,adj]

variable {k : ℕ}
theorem cost {p : Path} (h : Short k p) : Short k (p.map swap) := by
  obtain ⟨l,e,rfl⟩ := h
  refine ⟨l.map (fun r => (r.1,swap r.2)),by simpa using e,?_⟩
  clear e
  induction l with
  | nil => rfl
  | cons r l ih => simp [expand] at ih ⊢; exact ih

theorem turn {a : Gaps} {S : Set Cell} {x y : Cell} {A : Finset Site}
    (h : Lower.Placed a S x y k A) :
    Lower.Placed a (cellMap '' S) (cellMap x) (cellMap y) k (A.image swap) := by
  obtain ⟨v,i,j,m,w⟩ := h
  refine ⟨fun l => cellMap (v l),⟨congrArg _ i.start,congrArg _ i.finish,
    fun _ e => Set.mem_image_of_mem _ (i.inside _ e),?_⟩,?_,?_,?_⟩
  · intro l e
    rw [Step,coord,coord,adj]
    exact i.step _ e
  · intro l d n b eq
    have c := congrArg site eq
    simp only [coord] at c
    exact j l d n b (site_injective (inject c))
  · simpa only [steps,coord,diff,List.map_map,Function.comp_def] using cost m
  intro z hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨l,d,e,rfl⟩ := w r hr
  exact ⟨l,d,e,coord _⟩

end Turn

end HP3D.Profile.Runs.Strip
