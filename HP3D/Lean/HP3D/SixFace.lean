module

public import HP3D.SixCollect

/-! Choose a single shift assignment for the whole face, including any common additional objective. Realize all the returns on the disjoint row regions. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

variable {ι : Type} {t : Sample} {s : ℕ}

theorem total {M : Type} [AddCommMonoid M] (l : Tickets ι s)
    (f : Returns.Join ι (Fin s) → M) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by simp only [List.map_ofFn,List.sum_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

variable [Fintype ι]

def demand (F : FaceRows ι t) (gate : ι → ℤ → Bool) (f : Gaps → ℕ) :=
  ∑ i, along (F.panel i).x (served (gate i) f) (F.panel i).line

def Walks (F : FaceRows ι t) (a : ι → Fin s) (u : ι → ℕ) :=
  ∀ i, let r := F.panel i
       let y := r.left (a i)
       let z := F.level i
       Built r.line.word (F.region a i) (pt y r.line.first.first z)
         (pt (y+r.line.len-1) r.line.final.last z)
         r.line.cost (Line.kept y z r.line) (F.pool a) (restored r.line+u i)

theorem choose_shifts [DecidableEq ι] [NeZero s] {v w : ℕ} {δ : ℝ}
    (F : FaceRows ι t) (gate : ι → ℤ → Bool)
    (h : ∀ i, regular (F.panel i).line)
    (g : ∀ i, F.supported s i (F.panel i).x (F.panel i).line (gate i))
    (big : 2*t.span ≤ s) (prices : BoardBound t v w δ) (other : (ι → Fin s) → ℝ) :
    ∃ (a : ι → Fin s) (u : ι → ℕ), F.Walks a u ∧ expect other +
      ((v:ℝ)*F.demand gate countRun + w*F.demand gate countHH)/1000000 ≤
        other a + (∑ i, (u i:ℝ)) + 56*δ*F.demand gate countRun := by
  choose L prop using fun i => panel_bundle (h i) (g i)
  let J : (Σ i, Fin (L i).length) → Returns.Join ι (Fin s) := fun r => (L r.1).get r.2
  obtain ⟨a,e⟩ := prices big univ J (fun j _ => (prop j.1).1 _ (List.get_mem _ j.2)) other
  choose u cash_eq built using fun i => (prop i).2.2.2 a (F.pool a) enough
  refine ⟨a,u,built,?_⟩
  have r : ∑ j, ((J j).k : ℝ) = F.demand gate countRun := by
    rw [Fintype.sum_sigma,demand,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← (prop i).2.1,weight,Nat.cast_list_sum,List.map_map]
    exact total _ (fun j => (j.k:ℝ))
  have m : (F.demand gate countHH:ℝ) ≤ ∑ j, ((J j).hh.toNat:ℝ) := by
    rw [Fintype.sum_sigma,demand,Nat.cast_sum]
    refine sum_le_sum fun i _ => (Nat.cast_le.mpr (prop i).2.2.1).trans ?_
    rw [hhCount,Nat.cast_list_sum,List.map_map]
    exact (total (L i) (fun j => (j.hh.toNat:ℝ))).ge
  have y : ∑ j, (J j).cash a = ∑ i, (u i:ℝ) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [cash_eq]
    exact total _ (fun j => j.cash a)
  rw [r,y] at e
  refine le_trans ?_ e
  gcongr

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
