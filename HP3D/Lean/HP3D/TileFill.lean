module

public import HP3D.ReturnLocation

/-! A tile visits every cell in a prescribed footprint with consecutive H beads. Two disjoint tiles can be joined by a single step. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

def solid (n : ℕ) := List.replicate (n-1) (0:ℕ)

def Filled (s : Set Cell) (x y : Cell) (n : ℕ) :=
  0 < n ∧ ∃ B, Lower.Placed (solid n) s x y (n-1) B ∧ ∀ p ∈ s, site p ∈ B

variable {s t : Set Cell} {x y a b : Cell} {m n : ℕ}

theorem point (x : Cell) : Filled {x} x x 1 := by
  have h : Wire {x} x x 0 0 :=
    ⟨_,Trace.zero (Set.mem_singleton _),fun _ _ _ _ _ => by omega,steps_any ..⟩
  refine ⟨by decide,_,endpoints [] h,?_⟩
  rintro p rfl
  exact mem_insert_self ..

theorem solid_add (a : 0 < m) (b : 0 < n) :
    solid (m+n) = solid m ++ [0] ++ solid n := by
  unfold solid
  rw [show m+n-1=(m-1+1)+(n-1) by omega,List.replicate_add,List.replicate_add]
  rfl

theorem Filled.concat (h : Filled s x y m) (g : Filled t a b n)
    (p : Step y a) (d : Disjoint s t) : Filled (s∪t) x b (m+n) := by
  obtain ⟨u,B,f,c⟩ := h
  obtain ⟨v,D,j,l⟩ := g
  have r := (footprint f).2
  have q := (footprint j).1
  have z := f.append (endpoints [0] (Wire.edge p (step_ne p))) (by
    rintro w e (t|t)
    · exact t
    exact (Set.disjoint_left.mp d e (t.symm ▸ q)).elim)
  have w := z.append j (by
    rintro w (i|i|i) e
    · exact (Set.disjoint_left.mp d i e).elim
    · exact (Set.disjoint_left.mp d (i.symm ▸ r) e).elim
    exact i)
  unfold Filled
  rw [solid_add u v]
  refine ⟨by omega,_,w.mono ?_ (by omega) (Finset.Subset.refl _),?_⟩
  · rintro w ((e|rfl|rfl)|e)
    · exact .inl e
    · exact .inl r
    · exact .inr q
    exact .inr e
  rintro w (i|i)
  · exact mem_union_left _ (mem_union_left _ (c _ i))
  exact mem_union_right _ (l _ i)

theorem Filled.move (h : Filled s x y n) (f : Frame)
    (eq : ∀ w, w ∈ t ↔ ∃ p ∈ s, f.pos p = w) :
    Filled t (f.pos x) (f.pos y) n := by
  obtain ⟨a,B,v,c⟩ := h
  refine ⟨a,_,Returns.Layout.transform v f (fun w l => (eq _).mpr ⟨w,l,rfl⟩),?_⟩
  intro w g
  obtain ⟨p,l,rfl⟩ := (eq w).mp g
  rw [f.coord]
  exact mem_image_of_mem _ (c p l)

end Tiles

end HP3D.Profile.Runs
