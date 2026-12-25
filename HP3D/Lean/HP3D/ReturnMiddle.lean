module

public import HP3D.ReturnArms

/-! The middle segment between two selected H residues. The two directions use opposite diagonals for a single intervening bead. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def further (f : Bool) := roof 0 1 3 3 (2*sign f)
def middle (f : Bool) := insert (head 0 f) (insert (head 1 f) (further f))

theorem further_ok (x : ℤ) (f : Bool) : head x f ∉ further f := by
  cases f <;> simp [further,roof,top,head,sign]

theorem head_ne (f : Bool) : head 0 f ≠ head 1 f := by
  intro e
  have := congrFun e 0
  simp [head] at this

theorem head_edge (f : Bool) : Step (head 0 f) (head 1 f) := across 0 3 (sign f)

theorem outward (x : ℤ) (f : Bool) : Step (head x f) (pt x 3 (2*sign f)) := by
  cases f <;> simp [head,sign,step_delta] <;> decide

theorem insert_one (f : Bool) :
    ∃ v ∈ further f, Step (head 0 f) v ∧ Step v (head 1 f) := by
  cases f
  · refine ⟨pt 1 3 (2*sign false),.inr ⟨rfl,le_rfl,rfl⟩,?_,(outward 1 false).symm⟩
    simp [head,sign,step_delta]; decide
  refine ⟨pt 0 3 (2*sign true),.inl ⟨rfl,le_rfl,rfl⟩,outward 0 true,?_⟩
  simp [head,sign,step_delta]; decide

theorem crossing (f : Bool) (n : ℕ) (h : 0 < n) :
    Wire (middle f) (head 0 f) (head 1 f) n 7 := by
  match n with
  | 0 => omega
  | 1 =>
    apply (Wire.edge (head_edge f) (head_ne f)).mono _ (by decide)
    exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  | 2 =>
    obtain ⟨v,e,l,r⟩ := insert_one f
    apply (via l r (head_ne f)).mono _ (by decide)
    exact Set.insert_subset_insert (Set.insert_subset_insert (Set.singleton_subset_iff.mpr e))
  | n+3 =>
    have p : Wire (further f) (pt 0 3 (2*sign f)) (pt 1 3 (2*sign f)) (n+1) 5 :=
      wiring (across_rails 0 3 _).1 (by omega)
    exact enter_exit p (outward 0 f) (outward 1 f).symm (head_ne f)
      (further_ok _ _) (further_ok _ _)

theorem flank_pos {x p : ℤ} {f : Bool} {w : Cell} (h : w ∈ flank x p f) :
    w 0 = x ∧ (w 2 = 0 ∨ w 2 = sign f) := by
  simp only [flank,top,Set.mem_union,Set.mem_ofPred] at h
  tauto

theorem common {x p : ℤ} {f : Bool} {w : Cell}
    (a : w ∈ flank x p f) (b : w ∈ middle f) : w = head x f := by
  obtain ⟨u,v⟩ := flank_pos a
  rcases b with h|h|h
  · subst w; simp [head] at u; rw [← u]
  · subst w; simp [head] at u; rw [← u]
  have q : w 2 = 2*sign f := h.elim (fun c => c.2.2) (fun c => c.2.2)
  cases f <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

end Face

end HP3D.Profile.Runs.Returns
