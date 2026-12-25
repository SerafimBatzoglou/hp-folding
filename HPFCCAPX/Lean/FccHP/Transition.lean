module

public import FccHP.Section

/-! One step of the physical channel. Both HHH rows use the same
axial sign. At a compulsory cut choose the actual opposite partner
of the reference arm as the new origin. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M R T n : ℕ} {L : Alphabet q k M}
  {x y X Y d v p a : Site} {t : Tag q} {A B : f.Post L R T}

theorem Cut.reverse_axis (c : f.Cut L R T x y d v p a (-(n : ℤ)) n) :
    f.Cut L R T x y d (-v) (p-v) (a-v) (-(n : ℤ)) n := by
  have rev (x : Site) (j : ℤ) : onRow x (-v) j = onRow x v (-j) := by
    rw [onRow,onRow,zsmul_neg,neg_zsmul]
  refine ⟨c.scale,c.frame.reverse,c.edge,?_,?_⟩
  · intro i lo hi; rw [rev]; exact c.low _ (by omega) (by omega)
  · intro i lo hi; rw [rev]; exact c.high _ (by omega) (by omega)

/-- An actual pair of sections with the PP matching between them.
The tag parameter is the arm used to leave the first section. -/
def Transition (f : Fold w) (L : Alphabet q k M) (R T : ℕ) (v : Site) (n : ℕ)
    (x y : Site) (t : Tag q) :=
  ∃ X Y d p a, f.Section L v n x X t ∧ f.Section L v n y Y t.target ∧
    f.Cut L R T X Y d v p a (-(n : ℤ)) n ∧ (¬L.optional t → f.Through X Y v 0 0)

namespace Post

theorem FacingPost.transition (h : A.FacingPost B) (scale : Scale R T M) (axis : A.Axis v)
    (ok : f.Local L R T (f.pos A.i) (n+20*M)) (space : n+7*M+6 ≤ R/4)
    (anchor : ¬L.optional A.tag → Along A.b.start B.b.start) :
    f.Transition L R T v n (f.pos A.i) (f.pos B.i) A.tag := by
  have left := A.read_section axis (ok.shrink (by omega)) space
  have right := B.read_section (axis.parallel (.inr h.normal)) (ok.shift h.near (by omega)) space
  rw [h.tag] at right
  have line : f.GateLine (-A.dock.d) A.dock.v (f.pos B.b.start) n := by
    have aligned : A.dock.v = B.dock.v ∨ A.dock.v = -B.dock.v := by
      have base : A.Axis A.dock.v := .inl rfl
      rcases base.parallel (.inr h.normal) with e|e
      · exact .inl e.symm
      · exact .inr (by rw [e,neg_neg])
    rw [← h.normal]
    exact (B.gate_line (by omega)).change aligned
  have cut := A.window scale (ok.shrink (by omega)) (by omega) h.step line
  have through : ¬L.optional A.tag → f.Through (f.pos A.b.start) (f.pos B.b.start) v 0 0 := by
    intro g
    rw [Through,onRow,onRow,zero_zsmul,add_zero,add_zero]
    exact PPBond.of_edge (anchor g)
  rcases axis with e|e
  · rw [e] at cut
    exact ⟨_,_,_,_,_,left,right,cut,through⟩
  · have rev := cut.reverse_axis
    rw [e,neg_neg] at rev
    exact ⟨_,_,_,_,_,left,right,rev,through⟩

theorem next_section (A : f.Post L R T) (scale : Scale R T M) (axis : A.Axis v)
    (ok : f.Local L R T (f.pos A.i) (n+20*M)) (space : n+7*M+6 ≤ R/4) :
    ∃ B : f.Post L R T, B.dock.d = A.dock.d ∧ B.tag = A.tag.next.next ∧
      f.pos B.i ∈ box (3*M) (f.pos A.i) ∧
      f.Transition L R T v n (f.pos A.i) (f.pos B.i) A.tag := by
  have existsB : ∃ C : f.Post L R T, A.FacingPost C ∧
      (¬L.optional A.tag → Along A.b.start C.b.start) := by
    by_cases opt : L.optional A.tag
    · obtain ⟨C,h⟩ := A.facing_post scale (ok.shrink (by omega))
      exact ⟨C,h,fun e => (e opt).elim⟩
    · obtain ⟨C,h,t,_⟩ := A.forced scale (ok.shrink (by omega)) opt
      exact ⟨C,⟨h.opposite,t,f.adj_of_along h.edge⟩,fun _ => h.edge⟩
  obtain ⟨C,h,anchor⟩ := existsB
  have active := ok _ (C.center (by omega)) (box_mono h.near (by omega))
  obtain ⟨B,mid,t,d'⟩ := C.other (by omega) active
  exact ⟨B,by rw [d',h.normal,neg_neg],by rw [t,h.tag,Tag.target,Tag.flip_flip],
    by rw [mid]; exact h.near,by rw [mid]; exact h.transition scale axis ok space anchor⟩

end Post
end FccHP.Fold
