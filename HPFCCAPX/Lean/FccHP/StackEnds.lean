module

public import FccHP.StackGrid

/-! Forward starts and finishes. Equal-lane throughs and
reversals on neighboring lanes are actual FCC steps. -/
@[expose] public section
namespace FccHP.Stack
open Route
variable {w : Word} {f : Fold w} {i j u v u' v' x y z : ℤ}
namespace Grid
variable {G : Grid}

def start (G : Grid) (i u v : ℤ) : Site := (G.atX (i-1),height i u-1,v)
def finish (G : Grid) (i u v : ℤ) : Site := (G.atX (i+1),height i u+1,v)

theorem start_mem (G : Grid) (i u v : ℤ) :
    cart (G.start i u v) ∈ (G.visit i u v).sites := by
  have l := G.before i
  have r := G.gap i
  simp only [Visit.sites,Visit.marked,visit,pairs]
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨G.atX (i-1),Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩,
      by simp [outer,start,show G.atX (i-1) < G.atX i by omega]⟩))

theorem finish_mem (G : Grid) (i u v : ℤ) :
    cart (G.finish i u v) ∈ (G.visit i u v).sites := by
  have l := G.before i
  have r := G.gap i
  simp only [Visit.sites,Visit.marked,visit,pairs]
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨G.atX (i+1),Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩,
      by simp [outer,finish,show ¬ G.atX (i+1) < G.atX i by omega]⟩))

theorem through (G : Grid) (i u v : ℤ) : Near (G.finish i u v) (G.start (i+2) u v) := by
  unfold start finish
  rw [show i+2-1=i+1 by omega,
    show height (i+2) u-1 = height i u+1+1 by unfold height; omega]
  exact ystep _ _ _

theorem turn_start (G : Grid) (i u v : ℤ) : Near (G.start i u v) (G.start i u (v+1)) :=
  zstep _ _ _

theorem turn_finish (G : Grid) (i u v : ℤ) : Near (G.finish i u v) (G.finish i u (v+1)) :=
  zstep _ _ _

end Grid
end FccHP.Stack
