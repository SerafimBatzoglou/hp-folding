module

public import CubicHP.Unmatched

/-! Add the three idle rails to an installed cross. The resulting
    six strands supply all the required hydrophobic sites. -/
@[expose] public section
namespace CubicHP.Build
variable {g M w : ℕ} {u : Crew} {p : Trio} {A D S : Strand} {e : Fin g}

def Covered (ts : List Placed) (e : Fin g) (M w : ℕ) :=
  ∀ a ∈ tile (base e), ∀ y ∈ planes 0 (core (idle M w).gates), (Letter.H,y,a) ∈ contents ts

def fullTile (e : Fin g) (M w : ℕ) (u : Crew) (p : Trio) (A D S : Strand) :=
  tripleGroup (leaves (base e)) u (idle M w).gates p A D S ++ idleGroup M w e

theorem full_sources :
    (fullTile e M w u p A D S).map Placed.source = [A,D,S] ++ List.replicate 3 (idle M w) :=
  rfl

theorem park_matched (inst : Installed (base e) 0 (leaves (base e)) u
    A.gates D.gates (idle M w).gates S.gates p)
    (colA : A.white = false) (colD : D.white = false) (colS : S.white = false) :
    Parked g (K w*M) (region e) (fullTile e M w u p A D S) := by
  apply ((park_cross inst colA colD colS).append (park_idle M w e)
    (spares_disjoint _)).mono
  intro a ha
  left
  change a ∈ tile (base e)
  rw [tile_split,List.mem_append]
  exact ha

theorem full_covered (inst : Installed (base e) 0 (leaves (base e)) u
    A.gates D.gates (idle M w).gates S.gates p) :
    Covered (fullTile e M w u p A D S) e M w := by
  intro a ha y hy
  have barHit := (on_bar 0 y a _).mpr hy
  rw [fullTile,contents_append,triple_contents,idle_contents,List.mem_append]
  rw [tile_split,List.mem_append] at ha
  rcases ha with cross|idleRail
  · left
    apply inst.footprint_perm.mem_iff.mpr
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,cross,barHit⟩))
  · exact .inr (List.mem_flatMap.mpr ⟨a,idleRail,barHit⟩)

end CubicHP.Build
