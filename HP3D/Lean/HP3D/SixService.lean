module

public import HP3D.SixLoss

/-! A common loss bound for both prices on every row inside the vertical margins. No assumption on the spacing of individual requests. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

variable {l : Line} {m s : ℕ} {w y z r : ℤ}

theorem cover (a : y+8 ≤ r) (b : r+6 ≤ z) (l : Line) (x : ℤ) (s : ℕ)
    (f : Gaps → ℕ) (w : ℤ) :
    gross f l ≤ along x (served (band s w y z r) f) l +
      along x (served (early s) f) l + along x (served (late (w-s)) f) l := by
  induction l generalizing x with
  | last => exact le_rfl
  | cons c u l ih =>
    specialize ih (x+c.n)
    simp only [gross,along,served,band,early,late,decide_eq_true_eq]
    split_ifs <;> omega

def debt (m s : ℕ) (w : ℤ) (l : Line) :=
  4*m + 50*(s + ((l.len:ℤ)+s-w).toNat) + 2

theorem service (a : y+8 ≤ r) (b : r+6 ≤ z) (h : Exact l) (d : Dense m l.word)
    {f : Gaps → ℕ} (g : ∀ u, f u ≤ u.length) (w : ℤ) (s : ℕ) :
    gross f l + 2*m + 2 ≤ along 0 (served (band s w y z r) f) l + debt m s w l := by
  obtain ⟨i,j,e,p,t⟩ := left_loss h g 0 s
  obtain ⟨k,n,q,u,v⟩ := right_loss h g 0 (w-s)
  have := d [] i j e
  have := d k n [] (by rwa [List.append_nil])
  have := cover a b l 0 s f w
  unfold debt
  omega

theorem run_le (u : Gaps) : countRun u ≤ u.length := by
  have := LocalPath.slots_count u
  unfold countRun
  omega

theorem hh_le (u : Gaps) : countHH u ≤ u.length := by
  unfold countHH
  split <;> omega

theorem Part.service_bounds {v p q : Gaps} {rev : Bool} (t : Part (orient rev v) p l q)
    (d : Dense m (orient rev v)) (a : y+8 ≤ r) (b : r+6 ≤ z) (w : ℤ) (s : ℕ) :
    let gate := band s w y z r
    positives v + 1 ≤ l.chunks.length + along 0 (served gate countRun) l + debt m s w l ∧
    requests true (sizes 1 v) ≤ along 0 (served gate countHH) l + debt m s w l ∧
    along 0 (served gate countRun) l ≤ v.length := by
  dsimp only
  obtain ⟨x,u,g⟩ := t.flanks d
  obtain ⟨e,y'⟩ := t.stats
  obtain ⟨j,k,n⟩ := oriented rev v
  rw [t.1,List.length_append,List.length_append] at n
  have := service a b t.2.2.1 g run_le w s
  have := service a b t.2.2.1 g hh_le w s
  have := charge run_le l (band s w y z r) 0
  have := LocalPath.slots_count p
  have := LocalPath.slots_count q
  omega

end Parse

end Tiles

end HP3D.Profile.Runs
