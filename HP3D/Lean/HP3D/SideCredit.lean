module

public import HP3D.SideKept

/-! Count the simultaneous side and exchange tips, then remove all of them before counting any contacts from the earlier ledger. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Flank

variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {b : Chart} {f : Flags} {q : Token}

open Endcap
variable {h : r+s.len ≤ a.length} {J I : Finset Ix} {B : Finset Site} {p : Ix → Prop}

theorem Paid.gain_sites (v : Paid h b I J p B) :
    volume (restSet B I J) + (4*I.card + 6*J.card) ≤ volume B := by
  have t := Swap.count_edges (s:=s) (fun z e => (v.keeps.ready z e).inner) v.exchanges (by
    intro i g
    have d := v.keeps.ready i g
    have u := (s.target_ok (active_ok d.inner)).1
    exact ⟨(mem_sdiff.mp (v.untouched u d.prev)).1,
      (mem_sdiff.mp (v.untouched u d.aligned)).1⟩)
  have y := edges (fun _ g => (v.selected _ g).place) v.tips (by
    intro i g x u
    have m := (mem_inter.mp (faces (v.selected i g).place u)).2
    have f : x ∉ (remain h (Relay.joint h p)).image old := fun z =>
      (v.selected i g).near _ u (image_mono old (filter_subset ..) z)
    exact (mem_sdiff.mp (mem_sdiff.mp (v.plane m f)).1).1)
  unfold restSet
  omega

def Reward (h : r+s.len ≤ a.length) (p : Ix → Prop) (I J : Finset Ix) := ∃ B,
  credit (Profile.segment a r s.len) B + 117520*((4*I.card+6*J.card:ℕ):ℤ) ≤
    10*gain 6 (Profile.segment a r s.len) + 176280 ∧
  s.plane \ (remain h p).image old ⊆ B ∧
  ∀ i ∈ (moving h p) \ J, moved i ∈ B \ s.plane

theorem reward (v : Paid h b I J p B)
    (c : credit (Profile.segment a r s.len) B ≤ 10*gain 6 (Profile.segment a r s.len) + 176280) :
    Reward h (Relay.joint h p) I J := by
  refine ⟨restSet B I J,?_,fun _ g => v.plane (mem_sdiff.mp g).1 (mem_sdiff.mp g).2,
    fun _ g => v.still_moved (mem_sdiff.mp g).1 (mem_sdiff.mp g).2⟩
  have z := v.gain_sites
  unfold credit at *
  omega

def revised (h : r+s.len ≤ a.length) (I : Finset Ix) (R : Relay.Schedule) :=
  Relay.update R (Swap.chart h (Swap.jobs s I))

theorem earns {R : Relay.Schedule} (u : ∀ z ∈ I, Swap.Ready h z)
    (w : I ⊆ Release.losses h) (v : Relay.Valid s a r R (Swap.chart h (Swap.jobs s I)))
    (d : ∀ z ∈ s.grid, Relay.restored s R z → Release.removed h z)
    (f : ∀ z ∈ J, Ready h (revised h I R) z) :
    Reward h (Relay.joint h (Relay.restored s R)) I J := by
  obtain ⟨B,c,y⟩ := (legal (permitted f) v.legal).earns h
  have l := claims f y
  have t := Relay.previous_reports v l
  have g : Relay.Keeps h (Relay.restored s R) I (B ∪ J.image moved) := by
    refine ⟨u,?_,t,?_,d⟩
    · intro k hk i j
      exact (Swap.preserves (Swap.permitted u) k i).trans (t k hk i j)
    exact fun _ m e => Relay.restored_at h v l (grid_mem.mp m).1 e
  exact reward ⟨g,f,w,tips f y⟩ c

end Flank
end
end HP3D.Lower.Patch
