module

public import HP3D.StripFlexRun

/-! Record and recheck a sparse summary. Every active demand of the exported node must be retained. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def summary (c : ℕ) : Lane.Node :=
  ⟨frame (c >>> 16),Lane.Run.expand ((c >>> 52)%16384) (c >>> 66)⟩

def dominates (w v : ℕ) :=
  Lane.covers 20 9800 (merge 20 9800 w (fill 20 9800 524287)) v

def carries (i j : Lane.Node) := i.head.same j.head && dominates i.value j.value

def reports (m : List Lane.Node) (c : ℕ) : Bool :=
  match m[c%65536]? with
  | none => false
  | some i => Lane.check 20 9800 (summary c).value && carries (summary c) i

theorem dominates_ok {w v : ℕ} (a : Good w) (b : Good v) (e : dominates w v) : has w v := by
  rintro n p j r ⟨l,m,g⟩
  have h := atSlot p l m
  have q := filled 9800 (by decide : 524287 < bias 20)
  have d := Lane.cover (merged a q) b e h
  rw [Lane.bigger a q h,filling h (by decide)] at d
  have := g.1
  exact ⟨l,m,g.weaken (by omega)⟩

variable {q : Plan} {A : Offers} {i j : Lane.Node} {m : List Lane.Node} {c : ℕ}

theorem carried (a : Good i.value) (b : Genuine q A j) (h : carries i j) :
    Genuine q A i := by
  obtain ⟨u,k,t⟩ := b
  obtain ⟨w,l⟩ := Bool.and_eq_true_iff.mp h
  have e := Lane.Frame.equal w
  obtain ⟨r,v⟩ := i
  obtain ⟨s,y⟩ := j
  change r=s at e
  subst s
  refine ⟨a,k,?_⟩
  intro n Z f g p R E
  apply t n Z f g p R
  rintro d j' x ⟨i',a',⟨C,z,m',s',L,M,N⟩,J⟩
  exact E _ _ _ ⟨i',a',⟨C,z,m',s',L,M,dominates_ok a u l _ _ _ _ N⟩,J⟩

theorem report_ok (p : ∀ i ∈ m, Genuine q A i) (h : reports m c) :
    Genuine q A (summary c) := by
  unfold reports at h
  split at h
  · cases h
  rename_i i r
  obtain ⟨g,e⟩ := Bool.and_eq_true_iff.mp h
  exact carried (Lane.checked g) (p i (List.mem_of_getElem? r)) e

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
