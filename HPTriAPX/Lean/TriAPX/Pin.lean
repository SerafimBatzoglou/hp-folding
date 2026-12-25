module
public import TriAPX.Roof

/-! Three equal radii in the frame construction. The common point,
the three short routes and the lower patch endpoint are supplied by
the word and fold. -/
@[expose] public section
namespace TriAPX.Roof
open Finset
variable {w : Word} {k s : ℕ} {f : Fold w} {E R : ℤ} (U : Roof w k)

theorem spaced (tail : Tailed w s) {P : Fin 3 → ContactPair f}
    (h : ∀ i, (U.unit i).Captured (P i)) {i j : Fin 3} (ne : i ≠ j) :
    Disjoint (P i).circuit.openSites (P j).circuit.openSites := by
  have order (a b : Fin 3) (lt : a < b) :=
    (h a).separate (h b) tail (U.ordered a b lt)
  have d : Disjoint (P i).circuit.disk (P j).circuit.disk := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact order i j l
    exact (order j i l).symm
  exact d.mono sdiff_subset sdiff_subset

theorem point (sz : U.Sized E R) (tail : Tailed w s)
    {P : Fin 3 → ContactPair f} (h : ∀ i, (U.unit i).Captured (P i))
    {a : Edge w} (link : U.patch.Link f a) :
    ∃ u : Fin 3 → Ray,
      (∀ i, gauge ((P i).circuit.center R - f.pos U.origin - rayPoint (u i) R) ≤
        8*(E+10000*ceilRoot (E*R))) ∧
      ∀ i j, i ≠ j → u i ≠ u j ∧ ¬NextRay (u i) (u j) := by
  let d := ceilRoot (E*R)
  let b := E+10000*d
  have scale : Scale E R d := Scale.of_size (sz.unit 0).minimum (sz.unit 0).large
  have big : 100*b < R := by have := scale.sizes; unfold b; omega
  have reach := (U.reached sz h link).2.2
  have touch (i : Fin 3) : ∃ x ∈ (P i).circuit.rim, gauge (x-f.pos U.origin) + 10000*d ≤ b := by
    obtain ⟨x,hx,t⟩ := reach i
    exact ⟨x,hx,add_le_add_left t _⟩
  let pack : Fin 3 → Attached (f.pos U.origin) b := fun i =>
    ⟨(P i).circuit,E,R,d,scale,((h i).metric (sz.unit i)).1,((h i).metric (sz.unit i)).2,
      big,touch i⟩
  have t := Attached.three (S := univ) pack (fun _ _ _ _ ne => U.spaced tail h ne)
  obtain ⟨u,c,away⟩ := t.2 (by simp)
  exact ⟨u,fun i => c i (mem_univ _),fun i j => away i (mem_univ _) j (mem_univ _)⟩

theorem pin (cap : Isolated w) (odd : OddBlocks w) (tail : Tailed w s)
    (small : 22 * deficit f < k) (sz : U.Sized E R) :
    ∃ (P : Fin 3 → ContactPair f) (a : Edge w) (u : Fin 3 → Ray),
      (∀ i, (U.unit i).Captured (P i)) ∧ U.patch.Link f a ∧
      f.pos a.2 ∈ (P 2).circuit.rim ∧ gauge (f.pos a.2-f.pos U.origin) ≤ E ∧
      (∀ i, gauge ((P i).circuit.center R - f.pos U.origin - rayPoint (u i) R) ≤
        8*(E+10000*ceilRoot (E*R))) ∧
      ∀ i j, i ≠ j → u i ≠ u j ∧ ¬NextRay (u i) (u j) := by
  choose P h using fun i => (U.unit i).capture cap odd tail small
  obtain ⟨a,link⟩ := U.patch.force cap odd tail small
  obtain ⟨u,c,away⟩ := U.point sz tail h link
  obtain ⟨r,t,_⟩ := U.reached sz h link
  exact ⟨P,a,u,h,link,r,t,c,away⟩

end TriAPX.Roof
