module

public import HP3D.StripBurstProduced

/-! A reusable output may drop subthreshold fields. Every live demand and the exact frame must be preserved. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

open Train

def Frame.same (i j : Frame) :=
  decide (i.x=j.x ∧ i.y=j.y ∧ i.z=j.z ∧ i.a=j.a ∧ i.h.n=j.h.n ∧ i.h.v=j.h.v)

theorem Frame.equal {i j : Frame} (h : i.same j) : i=j := by
  rcases i with ⟨x,y,z,a,⟨n,b⟩⟩
  rcases j with ⟨t,u,v,w,⟨m,c⟩⟩
  simp only [same,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

def allows (w v : ℕ) :=
  covers 20 8400 (merge 20 8400 w (fill 20 8400 524287)) v

theorem allows_ok {w v : ℕ} (a : Valid w) (b : Valid v) (e : allows w v) :
    Contains w v := by
  rintro n p j r ⟨l,m,g⟩
  have h := inside p l m
  have q := filled 8400 (by decide : 524287 < bias 20)
  have d := cover (merged a q) b e h
  rw [bigger a q h,filling h (by decide)] at d
  have := g.1
  exact ⟨l,m,g.weaken (by omega)⟩

namespace Run

/-- The low 16 bits select the local result for export. The next 32 encode
the frame. A 14-bit length precedes the compressed demands. -/
def summary (c : ℕ) : Node :=
  ⟨frame (c >>> 16),expand ((c >>> 48)%16384) (c >>> 62)⟩

def reports (m : List Node) (c : ℕ) : Bool :=
  match m[c%65536]? with
  | none => false
  | some i =>
    let j := summary c
    j.head.same i.head && check 20 8400 j.value && allows j.value i.value

theorem report_ok {t : Bool → List Shape} {A : Offers} {m : List Node} {c : ℕ}
    (p : ∀ i ∈ m, Genuine t A i) (h : reports m c) : Genuine t A (summary c) := by
  unfold reports at h
  split at h
  · contradiction
  rename_i i r
  obtain ⟨a,b⟩ := p i (List.mem_of_getElem? r)
  simp only [Bool.and_eq_true] at h
  have l := checked h.1.2
  have u : Node.Played t A ⟨(summary c).head,i.value⟩ := by
    rw [Frame.equal h.1.1]
    exact b
  exact ⟨l,Node.enlarge u (allows_ok l a h.2)⟩

end Run

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
