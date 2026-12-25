module

public import HP3D.DepthStream

/-! On the common filter the selected width and all occupied level counts have uniform rates. The rates hold on arbitrary long input intervals. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Posts

theorem length_rate (L : Limit) (j : ℕ) :
    ∃ u, Regular L (fun a => (stream j a).length) u := by
  obtain ⟨u,g⟩ := rounded_rate (f:=fun m => (emit j m).length)
    (K:=1024) (k:=(key j).k) L (by have := (Key.data (member j)).1; omega)
    fun m => ⟨(width_close j m).1,(width_close j m).2.1⟩
  have e (a : Gaps) :
      (stream j a).length = collect (fun m => (emit j m).length) (sizes 1 a) := by
    rw [stream_eq,List.length_flatMap,collect]
  simp_rw [e]
  exact ⟨u,g⟩

theorem emission_rate (L : Limit) (j i : ℕ) : HasRate L (fun m => layer (emit j m) i) := by
  by_cases d : i < (key j).k
  · obtain ⟨p,q,_⟩ := Key.data (member j)
    refine rounded_rate L (k:=(key j).k) (K:=1824) (by omega) fun m => ?_
    have h : layer (emit j m) i ≤ (emit j m).length := List.countP_le_length
    have := Nat.mul_le_mul_right (key j).k h
    have := width_close j m
    have c := Nat.mul_le_mul_right (key j).k (almost j m i d)
    rw [Nat.add_mul] at c
    omega
  exact bounded_rate L (K:=42) fun m => Nat.lt_succ_of_le (few j m i (by omega))

theorem height_rate (L : Limit) (j i : ℕ) :
    ∃ u, Regular L (fun a => layer (stream j a) i) u := by
  obtain ⟨u,g⟩ := emission_rate L j i
  have e (l : List ℕ) :
      layer (l.flatMap (emit j)) i = collect (fun m => layer (emit j m) i) l := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      simp only [layer,collect,List.flatMap_cons,List.map_cons,List.sum_cons,
        List.countP_append] at ih ⊢
      rw [ih]
  simp_rw [stream_eq,e]
  exact ⟨u,g⟩

theorem stream_valid (j : ℕ) (a : Gaps) : Posts.Valid (key j).k (stream j a) := by
  rw [stream_eq]
  intro p g
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp g
  exact emits _ m _ h

theorem stream_size (j : ℕ) (a : Gaps) : (stream j a).length ≤ a.length+1 := by
  rw [stream_eq,← sum_sizes]
  generalize sizes 1 a = l
  induction l with
  | nil => exact le_rfl
  | cons m l ih =>
    rw [List.flatMap_cons,List.length_append,List.sum_cons]
    exact Nat.add_le_add (width_close _ _).2.2 ih

end

end HP3D.Profile.Runs.Depth
