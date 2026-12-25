module

public import FccHP.Fronts

/-! Transfer the alignment bound to points near bends. Enlarge the
defect and seed radius once, separately from thickening the sparse set. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y z d : Site} {R T : ℕ} {seeds : Finset Site}

noncomputable def stripZone (f : Fold w) (seeds : Finset Site) (R T : ℕ) :=
  (f.bad ∪ seeds).biUnion (box (R+(25*(4*T+4)+5))) ∪
    (f.sparse (6*(2*R+1)) T).biUnion (box R)

theorem stripZone_bound (f : Fold w) (seeds : Finset Site) (R T : ℕ) :
    (f.stripZone seeds R T).card * (T+1) ≤
      (f.deficit+seeds.card) * (2*R+200*T+211)^3 * (T+1) +
      288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 := by
  unfold stripZone
  apply (Nat.mul_le_mul_right _ (Finset.card_union_le _ _)).trans
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    apply (thick_bound _ _).trans
    rw [show 2*(R+(25*(4*T+4)+5))+1 = 2*R+200*T+211 by omega]
    exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right f.bad_bound _))
  · apply (Nat.mul_le_mul_right _ (thick_bound _ _)).trans
    rw [Nat.mul_right_comm,show 24*R+13 = 2*(6*(2*R+1))+1 by omega]
    exact Nat.mul_le_mul_right _ (f.sparse_bound _ _)

theorem stripZone_clean (out : x ∉ f.stripZone seeds R T) :
    f.Clean (R+(25*(4*T+4)+5)) x ∧
    ∀ z ∈ box (R+(25*(4*T+4)+5)) x, z ∉ seeds := by
  have miss (z : Site) (a : z ∈ box (R+(25*(4*T+4)+5)) x) : z ∉ f.bad ∪ seeds :=
    fun b => out (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,b,box_symm a⟩))
  exact ⟨fun z a => f.good_of_not_bad (fun b => miss z a (Finset.mem_union_left _ b)),
    fun z a b => miss z a (Finset.mem_union_right _ b)⟩

theorem nearby_front (le : 6*(2*R+1) ≤ T) (out : x ∉ f.stripZone seeds R T)
    (near : y ∈ box R x) (bend : f.BendSite y) :
    ∃ d ∈ dirs, f.BendAt d y ∧ f.Aligned (2*R) T d y := by
  have c := (stripZone_clean out).1
  obtain ⟨d,k,b⟩ := bend.edge (c.shift near)
  have a : y ∉ f.sparse (6*(2*R+1)) T :=
    fun i => out (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,i,box_symm near⟩))
  exact ⟨d,k,b,b.aligned (b.rich (c.shift near) a) le (c.shift near)⟩

theorem Uniform.mono {B C : Finset Site} (h : f.Uniform B z d) (sub : C ⊆ B) :
    f.Uniform C z d := ⟨fun _ m => h.clean _ (sub m),fun _ r => h.pair _ (r.mono sub)⟩

/-- Any bend in the inner box dictates the orientation at every boundary
point in that same box. The existence of the bend is a separate question. -/
theorem nearby_parallel (le : 6*(2*R+1) ≤ T) (out : x ∉ f.stripZone seeds R T)
    (near : y ∈ box R x) (bend : f.BendSite y) :
    ∃ d ∈ dirs, f.BendAt d y ∧ ∀ z ∈ box R x, (f.opps z).Nonempty →
      ∃ e, (e = d ∨ e = -d) ∧ f.Uniform (box (3*T+4) x) z e := by
  obtain ⟨d,k,b,a⟩ := nearby_front le out near bend
  refine ⟨d,k,b,?_⟩
  rintro t ht ⟨u,o⟩
  obtain ⟨e,i,l⟩ := a t (box_mono (box_add (box_symm near) ht) (by omega)) u o
  exact ⟨e,i,l.mono (fun _ m => box_mono (box_add (box_symm near) m) (by omega))⟩

end FccHP.Fold
