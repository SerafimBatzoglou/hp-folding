module

public import CubicHP.Boxes

/-! Extend each box exit to the common exterior. This uses only normal
rays. Even two different normals leave one common coordinate fixed. -/
@[expose] public section
namespace CubicHP.Ratio.Grid.Bank

variable {I : Type} {r B : ℤ} {A : Bank I r B} {x : Cell}

theorem free_axis (a b : Axis) : ∃ d : Axis, d ≠ a ∧ d ≠ b :=
  (show ∀ i j : Axis, ∃ d : Axis, d ≠ i ∧ d ≠ j by decide) a b

theorem arm_index {g h : A.Gate} (p : x ∈ arm g) (q : x ∈ arm h) : index g = index h := by
  obtain ⟨d,i,j⟩ := free_axis (face g).axis (face h).axis
  exact A.separate _ _ d (x d) (arm_fixed g p i) (arm_fixed h q j)

theorem arm_start (g : A.Gate) (p : x ∈ arm g) (e : x ∈ A.protectedSet) : x = g.val := by
  obtain ⟨i,h⟩ := e
  have a := (face g).ab.symm
  have eq := A.separate _ i _ _ (arm_fixed g p a) (h (face g).b)
  subst i
  have he := (h.face (face g)).2.antisymm (arm_open g p)
  have ht := height_eq g
  rw [Face.height_sub] at he ht
  calc
    x = (face g).atLevel ((face g).height x) (x (face g).b) (x (face g).c) := (Face.restore ..).symm
    _ = g.val := by
      rw [p.2.2 _ a,p.2.2 _ (face g).ac.symm,
        show (face g).height x = (face g).height g.val by omega,Face.restore]

theorem arm_dominant (g : A.Gate) (p : x ∈ arm g) (e : x ∉ A.protectedSet) :
    (face g).Dominant (x - A.center (index g)) := by
  have t : r < (face g).height (x - A.center (index g)) := by
    by_contra! h
    have m := arm_open g p
    apply e
    refine ⟨index g,fun d => ?_⟩
    by_cases l : d = (face g).axis
    · subst d
      have := box g (face g).axis
      unfold Face.height Face.sign at m h
      split at m <;> rename_i he <;> simp only [he,ite_true,ite_false,Bool.false_eq_true] at h <;> omega
    exact arm_fixed g p l
  have := box g (face g).axis
  refine ⟨by omega,fun d n => ?_⟩
  have a := arm_fixed g p n
  rw [Pi.sub_apply]
  omega

theorem arm_unique (g h : A.Gate) (p : x ∈ arm g) (q : x ∈ arm h) : g = h := by
  by_cases e : x ∈ A.protectedSet
  · exact Subtype.ext ((arm_start g p e).symm.trans (arm_start h q e))
  have i := arm_index p q
  have d := arm_dominant g p e
  rw [i] at d
  have f := d.unique (arm_dominant h q e)
  have l := height_eq g
  rw [i,f,Face.height_sub] at l
  have s := height_eq h
  rw [Face.height_sub] at s
  have fixed := p.2.2
  rw [f] at fixed
  have eq (j : Axis) (n : j ≠ (face h).axis) : g.val j = h.val j :=
    (fixed j n).symm.trans (q.2.2 j n)
  apply Subtype.ext
  calc
    g.val = (face h).atLevel ((face h).height g.val) (g.val (face h).b) (g.val (face h).c) :=
      (Face.restore ..).symm
    _ = h.val := by
      rw [eq _ (face h).ab.symm,eq _ (face h).ac.symm,
        show (face h).height g.val = (face h).height h.val by omega,Face.restore]

theorem port_inj : Function.Injective (port (A := A)) := by
  intro g h e
  exact arm_unique g h (arm_port g) (e.symm ▸ arm_port h)

def cost (B : ℤ) := Network.extra (Outlet.cost B) (cube B).card

noncomputable def network (A : Bank I r B) :
    Network (fun g : A.Gate => g.val) A.protectedSet (cost B) :=
  (Outlet.network B).extend (f := port) (arm := arm) (D := cube B)
    ⟨port_inj,A.protected_inside,fun g _ h => mem_cube.mpr (arm_inside g h),
     fun g _ h => mem_cube.mpr (arm_inside g h),
     fun g _ => arm_start g,fun g h _ => arm_unique g h,arm_path⟩

end CubicHP.Ratio.Grid.Bank
