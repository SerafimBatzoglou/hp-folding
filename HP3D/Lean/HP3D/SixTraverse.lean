module

public import HP3D.SixRoute

/-! A complete route on an actual half string suffices to realize every assigned payment. The cost bound sums the per-row costs and four exit segments. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

open FaceRows
variable {ι : Type} [Fintype ι] {t : Sample} {s : ℕ}

def turns (F : FaceRows ι t) := (∑ i, costAt F i) + 4

variable [DecidableEq ι]

def Traverses (F : FaceRows ι t) (a : ι → Fin s) (w n : ℕ) (f : Bool) (b : Gaps) :=
  ∃ (d : ι → Bool) (i j : ι) (p r q : Gaps),
    b=p++r++q ∧ Route F a w d univ r i j ∧
    d i=(!f) ∧ F.level i=0 ∧ F.level j≠0 ∧
    2+(port F a w i (d i)).cost < Lower.span p ∧
    (port F a w j (!(d j))).cost+2+n ≤ Lower.span q

variable {F : FaceRows ι t} {a : ι → Fin s} {w n : ℕ} {f : Bool}
  {b : Gaps} {u : ι → ℕ}

theorem traverse (h : Prism.Fits w n f F a) (p : F.Walks a u)
    (d : 0 < n) (g : Traverses F a w n f b) :
    Half n f b (turns F) ((Prism.place w f).carry (F.pool a)) (Prism.amount F u) := by
  obtain ⟨r,i,j,x,y,z,rfl,t,k,l,o,v,e⟩ := g
  obtain ⟨m,c,b⟩ := t.chain h p
  rw [turns,← c,add_comm m]
  apply close (A:=F.pool a) b _ d _ _ (r:= !(r j)) _ _ _ _ v e
  · rintro a ⟨i,_,u⟩
    exact lane_sub h i u
  · rw [k]
    exact (port_data ..).1
  · exact (port_data ..).2.trans l
  · exact (port_data ..).1
  · exact fun q => o ((port_data ..).2.symm.trans q)
  · exact (endpoints (room h j) _ _).1
  exact (endpoints (room h j) _ _).2

end Pads
end

end Tiles

end HP3D.Profile.Runs
