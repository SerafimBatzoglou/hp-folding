module

public import SquareHP.EndBoxes

/-! The actual rejected mobile groups form one explicit finite set.
    The end test is applied only after the local tests. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Wall

theorem mobileBlock : Program.Block 10 := .inr (.inl rfl)

variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)

def LargeRadii : Prop := ∀ j, j < P.size.groups → 17*(P.Z:ℤ) ≤ 2*(P.z 10 j:ℤ)

noncomputable def omitted := P.program.dropped f low mobileBlock
noncomputable def ends := ((Finset.range P.size.groups) \ P.omitted f low).filter
  (fun j => ¬P.safe f j)
noncomputable def rejects := P.omitted f low ∪ P.ends f low

theorem omitted_count : (P.omitted f low).card*3 ≤ 400*(P.size.ceiling-f.score) := by
  have e := P.program.drop_bound f low mobileBlock
  exact e.trans (Nat.mul_le_mul_left 400 (P.program.local_loss f mobileBlock))

theorem active {j : ℕ} (hj : j < P.size.groups) (n : j ∉ P.omitted f low) :
    P.Cluster f low mobileBlock j :=
  ⟨hj,P.program.kept f low mobileBlock (P.rules mobileBlock) hj n⟩

theorem at_end {j : ℕ} (e : j ∈ P.ends f low) :
    P.Cluster f low mobileBlock j ∧ ¬P.safe f j := by
  obtain ⟨m,g⟩ := Finset.mem_filter.mp e
  obtain ⟨i,n⟩ := Finset.mem_sdiff.mp m
  exact ⟨P.active f low (Finset.mem_range.mp i) n,g⟩

theorem retained {j : ℕ} (hj : j < P.size.groups) (n : j ∉ P.rejects f low) :
    P.Cluster f low mobileBlock j ∧ P.safe f j := by
  have k := not_or.mp (mt Finset.mem_union.mpr n)
  exact ⟨P.active f low hj k.1,by_contra fun h => k.2 (Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj,k.1⟩,h⟩)⟩

theorem confine (S : P.Scaled) (T : P.FrameBound) :
    ∃ x y : P.program.Entry f, ∃ U : P.program.Brackets f x y, ∃ A r l, P.Confinement f low U A r l := by
  obtain ⟨x,y,U⟩ := P.program.brackets f low
  obtain ⟨A,r,l,L⟩ := P.layout f low U S
  exact ⟨x,y,U,A,r,l,L.confine S T⟩

theorem ends_count (S : P.Scaled) (T : P.FrameBound) (R : P.LargeRadii) :
    (P.ends f low).card ≤ 66690 := by
  obtain ⟨x,y,U,A,r,l,C⟩ := P.confine f low S T
  have := C.scale.positive
  have := C.scale.small
  apply Strip.end_count (Q := P.QZ) (Z := P.Z) (b := 17*(P.Z:ℤ)-20*P.wallMargin)
    (P.center f) (by omega) (by omega) (by omega)
  · intro i hi
    obtain ⟨G,n⟩ := P.at_end f low hi
    exact ⟨(C.strip S G).1,n⟩
  intro i hi j hj ne
  have a := (P.at_end f low hi).1
  have b := (P.at_end f low hj).1
  have := R i a.valid
  have := R j b.valid
  have := center_distance a b S ne
  omega

theorem reject_count (S : P.Scaled) (T : P.FrameBound) (R : P.LargeRadii) :
    (P.rejects f low).card*3 ≤ 400*(P.size.ceiling-f.score)+3*66690 := by
  have := P.omitted_count f low
  have := P.ends_count f low S T R
  have := Finset.card_union_le (P.omitted f low) (P.ends f low)
  unfold rejects
  omega

end SquareHP.Rails.Size.Plan
