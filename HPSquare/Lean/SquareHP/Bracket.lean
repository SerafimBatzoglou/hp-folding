module

public import SquareHP.Ends

/-! Unless a path is extreme at its B endpoint, the extra contact of a
    bend must lie on the same A arm as the ordinary inward contacts. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}

namespace Spine
variable {c d d' : f.graph.ConnectedComponent} (C : B.Spine f c) (e : Bool)
    (D : B.Spine f d)

noncomputable def key := B.coord (C.atEnd e 0)

theorem key_ne (ne : c ≠ d) : C.key e ≠ D.key e := by
  intro eq
  have h : C.atEnd e 0 = D.atEnd e 0 :=
    B.coord_inj (by rw [C.fixed e D 0 (by decide)]) eq
  have a := (C.run e).comp 0 (by decide)
  rw [h,(D.run e).comp 0 (by decide)] at a
  exact ne a.symm

theorem extra_away : C.extra e ≠ D.atEnd e 1 := by
  intro eq
  have a := C.extra_comp e
  rw [eq,(D.run e).comp 1 (by decide)] at a
  subst d
  have equal := B.only_visit f ((D.run e).full 1 (by decide)) ((C.run e).full 1 (by decide))
    (D.fixed e C 1 (by decide)) (((D.run e).comp 1 (by decide)).trans
      ((C.run e).comp 1 (by decide)).symm)
  exact C.extra_ne e (eq.trans equal)

theorem extra_compare (h : C.Bent e) (ne : c ≠ d) :
    (C.key e < D.key e ↔ (C.extra e).val.val < (D.atEnd e 1).val.val) ∧
    (D.key e < C.key e ↔ (D.atEnd e 1).val.val < (C.extra e).val.val) := by
  have eq := Eq.trans h (C.fixed_page e D)
  have diff : C.atEnd e 0 ≠ D.atEnd e 0 :=
    fun eq => C.key_ne e D ne (congrArg B.coord eq)
  have colors : (B.arm (C.atEnd e 0)).val < 11 ↔ (B.arm (D.atEnd e 0)).val < 11 := by
    rw [C.fixed e D 0 (by decide)]
  have a := B.page_compare f (C.edge e) ((D.run e).step 0 (by decide)) eq
    colors diff (C.extra_away e D)
  have b := B.page_compare f ((D.run e).step 0 (by decide)) (C.edge e) eq.symm
    colors.symm diff.symm (C.extra_away e D).symm
  have x : B.coord (C.extra e) = (C.extra e).val.val := by rw [coord,ite_eq_left (C.extra_A e)]
  have y : B.coord (D.atEnd e 1) = (D.atEnd e 1).val.val := by rw [coord,ite_eq_left (D.inner_A e)]
  rw [x,y] at a b
  exact ⟨a,b⟩

theorem bracket (E : B.Spine f d') (h : C.Bent e) (ne : c ≠ d) (ne' : c ≠ d')
    (l : D.key e < C.key e) (r : C.key e < E.key e) :
    B.arm (C.extra e) = B.arm (C.atEnd e 1) := by
  have lo := (C.extra_compare e D h ne).2.mp l
  have hi := (C.extra_compare e E h ne').1.mp r
  rcases lt_trichotomy (B.arm (C.extra e)).val (B.arm (C.atEnd e 1)).val with a|a|a
  · rw [C.fixed e D 1 (by decide)] at a
    exact False.elim (not_lt.mpr lo.le (B.arm_lt a))
  · exact Fin.ext a
  · rw [C.fixed e E 1 (by decide)] at a
    exact False.elim (not_lt.mpr hi.le (B.arm_lt a))

end Spine

theorem arm_budget (B : s.Program) (a : Fin 21)
    (U : Finset (HPos B.schedule.tape.word)) (sub : ∀ i ∈ U, B.arm i = a) :
    U.card ≤ s.largest := by
  let g : Fin (s.width (row a.val)) → HPos B.schedule.tape.word :=
    fun j => (Mark.mk a j : Mark s).site B.schedule.tape
  have h : U ⊆ Finset.univ.image g := by
    intro i hi
    obtain ⟨⟨b,j⟩,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
    have eq := sub _ hi
    rw [arm,B.arm_site] at eq
    change b = a at eq
    subst b
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have a' := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_univ,Fintype.card_fin] at a'
  exact a'.trans (s.bounds _).2

end SquareHP.Rails.Size.Program
