module

public import HP3D.StripBurstRoots

/-! A linked bank, verified restarts and finite ranks imply the entire third strip estimate. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

namespace Run

variable {t : Bool → List Shape} {bank : Bank} {n : ℕ} {A : Offers} {l roots : List ℕ}

theorem bounded (p : ∀ c ∈ l, Genuine t A (summary c)) :
    ∃ m : ℕ, ∀ c ∈ l, ∃ k, k ≤ m ∧
      let i := summary c
      forest A k i.head.x i.head.y i.head.z i.head.a (i.menu t) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons c l ih =>
    obtain ⟨k,d⟩ := (p c (by simp)).2
    obtain ⟨m,f⟩ := ih (fun i g => p i (List.mem_cons_of_mem _ g))
    refine ⟨max k m,?_⟩
    intro i g
    rcases List.mem_cons.mp g with rfl|g
    · exact ⟨k,le_max_left _ _,d⟩
    obtain ⟨j,w,e⟩ := f i g
    exact ⟨j,w.trans (le_max_right _ _),e⟩

theorem begins (a : initialOK bank)
    (p : ∀ c ∈ bank 0, Genuine t (offers t bank) (summary c)) :
    ∃ m, Beginnings (offers t bank) (forest (offers t bank)) m := by
  obtain ⟨m,h⟩ := bounded p
  refine ⟨m,?_⟩
  rintro x y z b d (⟨l,_⟩|⟨c,g,w,rfl⟩)
  · simp at l
  obtain ⟨k,v,f⟩ := h c g
  simp only [Frame.window,List.cons.injEq,and_true] at w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := w
  refine ⟨k,_,v,f,?_⟩
  intro u i r e
  have q : u=[] := by
    obtain ⟨_,⟨⟨l,j⟩,_⟩,_⟩ := e
    rw [blank (first a g)] at j
    exact (List.append_eq_nil_iff.mp j.symm).2
  subst u
  exact ⟨rfl,e⟩

theorem paid (a : Book t) (b : HasBare t) (e : initialOK bank) (p : complete bank)
    (h : matchesAll bank n (bank 0) roots) (s : Span t bank 1 n) :
    Affine.Paid 3 := by
  obtain ⟨m,g⟩ := begins e (rooted s e h)
  exact sufficient (B:=1048576) (closed _) g (open_all a e p) (last_bare a b e)

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
