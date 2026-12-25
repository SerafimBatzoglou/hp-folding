module

public import CubicHP.TriangleWalk

/-! Each end has three distinct free tips. Their outward rays
    miss the labeled footprint, even in the two cap planes. -/
@[expose] public section
namespace CubicHP.Build

def Crew.inputs (r : Crew) := [r.ab,r.bc,r.enter]
def Crew.outputs (r : Crew) := [r.ab,r.bc,r.leave]

theorem Crew.input_split {r : Crew} {b : Rail} (h : (r.rails b).Nodup) :
    r.inputs.Nodup ∧ ∀ c ∈ r.inputs, c ≠ b ∧ c ≠ r.leave := by
  simp [rails,arms] at h
  simp [inputs]
  grind

theorem Crew.output_split {r : Crew} {b : Rail} (h : (r.rails b).Nodup) :
    r.outputs.Nodup ∧ ∀ c ∈ r.outputs, c ≠ b ∧ c ≠ r.enter := by
  simp [rails,arms] at h
  simp [outputs]
  grind

variable {b : Rail} {x : ℤ} {r u : Crew} {a d n s : List ℕ} {p : Trio}

theorem Installed.clear (h : Installed b x r u a d n s p) (dis : (r.rails b).Nodup)
    {l : Letter} {y : ℤ} {c : Rail} (m : (l,y,c) ∈ p.all) :
    (c ∈ r.inputs → x ≤ y) ∧ (c ∈ u.outputs → y ≤ finish x n) := by
  have ins := h.footprint_perm.mem_iff.mp m
  have span : x ≤ finish x n := by unfold finish; omega
  simp only [footprint,List.mem_append] at ins
  rcases ins with (k|k)|k
  · obtain ⟨eq,_,lt⟩ := before_mem k
    refine ⟨fun m => ?_,fun _ => by omega⟩
    obtain ⟨cb,ce⟩ := (Crew.input_split dis).2 _ m
    exact (eq.elim cb ce).elim
  · obtain ⟨_,lo,hi⟩ := stack_mem k
    exact ⟨fun _ => lo,fun _ => hi⟩
  · obtain ⟨eq,lt,_⟩ := after_mem k
    refine ⟨fun _ => by omega,fun m => ?_⟩
    obtain ⟨cb,ce⟩ := (Crew.output_split (h.distinct dis)).2 _ m
    exact (eq.elim ce cb).elim

end CubicHP.Build
