module

public import HP3D.DepthFlight

/-! Cap the ordered rows and return the physical half in its own frame. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Tiles.Pads Sweep
noncomputable section

variable {n B P w : ℕ} {f : Bool} {b : Gaps} {u : Fin n → Gaps}
  {tip : Fin n → Bool → Tip} {A : Fin n → Finset Site} {m v : Fin n → ℕ}

theorem Flight.half (h : Flight w P f u tip A m v) (g : Schedule u B P b)
    (d : 2 ≤ n) :
    Half n f b ((∑ i, (m i+9)) + 4) ((Prism.place (w+2) f).carry (univ.biUnion A))
      (∑ i, v i) := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨p,r,q,j,k,e,l,y,z,c,a⟩ := h.route g (n-1) i (by unfold i; simp; omega)
  have x : Ici i=univ := by ext m; simp [i]; exact Nat.zero_le m.val
  rw [x] at a c
  rw [e,← c,add_comm k]
  have zi : i.val=0 := rfl
  have t := h.short i (dir n f i)
  have b := h.short j (!(dir n f j))
  have := span_le p
  have := span_le q
  apply Pads.close a _ (by omega) _ _ (r:= !(dir n f j)) _ _ _ _ (by omega) (by omega)
  · rintro a ⟨m,_,r,s,u,v⟩
    cases f <;> simp [shell,v,Sweep.level,Prism.sign] <;> omega
  · exact h.edge i _
  · rw [h.atLevel,zi]; cases f <;> simp [Sweep.level,Prism.sign]
  · exact h.edge j _
  · rw [h.atLevel]; cases f <;> simp [Sweep.level,Prism.sign] <;> omega
  · exact (h.ends j _).1
  exact (h.ends j _).2

end

end HP3D.Profile.Runs.Depth
