module

public import HP3D.StripPool

/-! An H at either bridge entrance can claim neighbors from the combined pool. Translation preserves all those claims. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour
namespace Panel
open Bend

def here (x y : ℤ) (n : ℕ) (f : Bool) :=
  if f then firstAt x y 0 n else lastAt x y 0 n

def position (p q : Panel) (n : ℕ) (f : Bool) :=
  let v := here p.y q.x n f
  (v 0+16).toNat + 33 + 429*(p.n+(v 2).toNat)

def reward (p q : Panel) (n : ℕ) (f : Bool) :=
  touched (bit (p.position q n f)) (p.pool q)

variable {p q : Panel} {x y : ℤ}

theorem local_point (a : Bend.allowed x y) (n : ℕ) (f : Bool) :
    -1 ≤ here x y n f 0 ∧ here x y n f 0 ≤ 4 ∧ here x y n f 1=0 ∧
      0 ≤ here x y n f 2 := by
  unfold Bend.allowed at a
  cases f <;> simp [here,firstAt,lastAt,solo,Bend.tip] <;>
    split_ifs <;> simp <;> omega

theorem located (h : Bend.allowed p.y q.x) (z : ℤ) (n : ℕ) (f : Bool) :
    (rise z).pos (point (p.position q n f)) =
      raiseFrame.pos ((rise (z+p.n-1)).pos (here p.y q.x n f)) := by
  have r := local_point h n f
  apply extCell <;> simp [rise,raiseFrame,Frame.pos,point,position] <;> omega

theorem reward_le (a : 0<p.n) (h : Bend.allowed p.y q.x) (z : ℤ) (n : ℕ) (f : Bool) :
    p.reward q n f ≤ links {site ((rise (z+p.n-1)).pos (here p.y q.x n f))}
      (p.available q z) := by
  have b := touched_le (bit (p.position q n f)) (p.pool q)
  rw [single_mark,← Frame.count (rise z)] at b
  have c := b.trans (links_mono (Subset.refl _) (pool_level a z))
  rw [← Frame.count raiseFrame]
  have d : (rise z).atSite (atSite (p.position q n f)) =
      raiseFrame.atSite (site ((rise (z+p.n-1)).pos (here p.y q.x n f))) := by
    rw [atSite,← Frame.coord,← Frame.coord,located h]
  simp only [Frame.carry,image_singleton,d] at c ⊢
  exact c

theorem first_trans (x y z : ℤ) (n : ℕ) :
    (rise z).pos (here x y n true) = firstAt x y z n := by
  simp only [here,firstAt,solo]
  split_ifs <;> simp [rise_pt]

theorem last_trans (x y z : ℤ) (n : ℕ) :
    (rise z).pos (here x y n false) = lastAt x y z n := by
  change (rise z).pos (lastAt x y 0 n) = _
  simp only [lastAt,solo]
  split_ifs <;> simp [rise_pt]

theorem Connect.first {r : ℕ} (a : 0<p.n) (h : Bend.allowed p.y q.x) (n : ℕ)
    (e : r ≤ p.across q + p.reward q n true) : Connect p q [0,n] r := by
  intro z
  have g := reward_le a h z n true
  rw [first_trans,available] at g
  have := p.across_le q z
  exact Joint.takeFirst h (Subset.refl _) (by omega)

theorem Connect.last {r : ℕ} (a : 0<p.n) (h : Bend.allowed p.y q.x) (n : ℕ)
    (e : r ≤ p.across q + p.reward q n false) : Connect p q [n,0] r := by
  intro z
  have g := reward_le a h z n false
  rw [last_trans,available] at g
  have := p.across_le q z
  exact Joint.takeLast h (Subset.refl _) (by omega)

end Panel
end Detour
end

end HP3D.Profile.Runs.Strip
