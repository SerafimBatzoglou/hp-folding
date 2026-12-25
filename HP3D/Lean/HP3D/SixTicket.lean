module

public import HP3D.SixRequest

/-! A single external join can emit one addressed request or none. The contour option restores exactly the same chain bonds. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

abbrev Tickets (ι : Type) (s : ℕ) := List (Returns.Join ι (Fin s))

def weight {ι : Type} {s : ℕ} (v : Tickets ι s) := (v.map Returns.Join.k).sum
def hhCount {ι : Type} {s : ℕ} (v : Tickets ι s) := (v.map fun j => j.hh.toNat).sum
def cash {ι : Type} {s : ℕ} (v : Tickets ι s) (a : ι → Fin s) :=
  (v.map fun j => j.cash a).sum

def countRun (w : Gaps) := positives w - 1
def countHH (w : Gaps) := if 1 < positives w ∧ positives w < w.length then 1 else 0
def bonds (w : Gaps) := w.length - positives w

def Proper (l : Chunk) (w : Gaps) (r : Chunk) :=
  LocalPath.Buffered w ∧ 1 ≤ positives w ∧ Facing l r

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {s : ℕ}
  {i : ι} {w : Gaps} {x : Fin s → ℤ} {l r : Chunk} {on : Bool}

theorem ticket (h : ∀ b, (F.panel i).line.Source ((F.panel i).left b) (x b))
    (p : Proper l w r) (n : on = true → Nonempty (F.Neighbors i x)) :
    ∃ v : Tickets ι s, (∀ j ∈ v, Addressed t j) ∧
      weight v = (if on then countRun w else 0) ∧
      (if on then countHH w else 0) ≤ hhCount v ∧
      ∀ a D, Full (F.free a) D →
      ∃ u : ℕ, (u:ℝ) = cash v a ∧ F.PathAt a i D (x (a i)) l w r u := by
  obtain ⟨g,y,d⟩ := p
  by_cases b : on = true ∧ 1 < positives w
  · obtain ⟨R⟩ := n b.1
    obtain ⟨j,b₀,e,j',q⟩ := paid R h g (k:=countRun w)
      (by unfold countRun; omega) (by unfold countRun; omega) d
    refine ⟨[j],by simpa,?_,?_,?_⟩
    · simp [weight,b.1,← e,countRun]
    · simp only [b.1,ite_true,countHH,hhCount,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,add_zero]
      split
      · rename_i m
        rw [j' m.2]; decide
      exact Nat.zero_le _
    simpa [cash] using q
  refine ⟨[],by simp,?_,?_,fun _ _ _ => ⟨0,by simp [cash],detour g y d⟩⟩
  · simp only [weight,List.map_nil,List.sum_nil,countRun]
    split
    · rename_i g
      have : ¬ 1 < positives w := fun z => b ⟨g,z⟩
      omega
    rfl
  simp only [hhCount,countHH,List.map_nil,List.sum_nil]
  split
  · rename_i g
    rw [ite_eq_right (fun z => b ⟨g,z.1⟩)]
  exact le_rfl

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
