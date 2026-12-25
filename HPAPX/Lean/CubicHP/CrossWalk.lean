module

public import CubicHP.FreeTips
public import CubicHP.Packing

/-! Actual edge programs on a cross centered at any transverse
    lattice point. No restrictions on the packet contents are needed. -/
@[expose] public section
namespace CubicHP
namespace Build

def leaves (b : Rail) : Crew :=
  ⟨(b.1+1,b.2),(b.1-1,b.2),(b.1,b.2+1),(b.1,b.2-1)⟩

theorem leaves_fit (b : Rail) : (leaves b).Fits b := by
  rcases b with ⟨u,v⟩
  intro a h
  simp [Crew.arms,leaves] at h
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [alongX,Adj,dirs,Prod.mk_sub_mk]

theorem leaves_distinct (b : Rail) : ((leaves b).rails b).Nodup := by
  rcases b with ⟨u,v⟩
  simp [Crew.rails,Crew.arms,leaves]
  omega

end Build
namespace Graph
open Build
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

theorem cross_walk (pos : 0 < w) {t : EdgeTriple g} (tri : G.triangle t) (b : Rail) (x : ℤ) :
    ∃ u p, Installed b x (leaves b) u
      (G.dataStrand name .AB t.2.1).gates (G.dataStrand name .BC t.2.2).gates
      (idle M w).gates (G.acStrand name t.1).gates p ∧ Single p.all := by
  simp only [dataStrand,leftName,rightName,acStrand,acLeft,acRight,tri.1,tri.2.1,tri.2.2]
  exact triangle_walk _ _ _ pos b x _ (leaves_fit b) (leaves_distinct b)

end Graph
end CubicHP
