module
public import TriAPX.PacketDegree

/-! A false projected input clause costs at least one failed
output row in its own packet. No consistency promise is needed. -/
@[expose] public section
namespace TriAPX.Source.Packet
open Finset
variable {n v : ℕ} (F : CubicHP.Clause.Formula n v)

def extend (a : CubicHP.Clause.Assignment v) : Assignment (width n v) :=
  fun x => match (col n v).symm x with
  | .inl y => bit (a y)
  | .inr (.inl k) => decide (a (F.var k) = F.sign k)
  | .inr (.inr _) => false

def project (n : ℕ) (a : Assignment (width n v)) : CubicHP.Clause.Assignment v :=
  fun x => digit (a (orig n x))

theorem copy (a : CubicHP.Clause.Assignment v) (i : Fin n) (j : Fin 3) :
    extend F a (proxy v i j) = true ↔ a (F.var (i,j)) = F.sign (i,j) := by
  simp [extend,proxy]

theorem one (i : Fin n) (a : Assignment (width n v)) :
    (main v i).trueAt a ↔ ∃ j, a (proxy v i j) = true := by
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨j,h⟩
  fin_cases j
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr h)

theorem complete (a : CubicHP.Clause.Assignment v) (h : ∀ i, CubicHP.Clause.TrueAt F a i) :
    failures (formula F) (extend F a) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r m
  apply (mem_filter.mp m).2
  obtain ⟨⟨i,u⟩,rfl⟩ := (row n).surjective r
  rw [atRow]
  rcases u with q|⟨j,b⟩
  · obtain ⟨k,e⟩ := h i
    exact (one i _).mpr ⟨k,(copy F a i k).mpr e⟩
  by_cases t : a (F.var (i,j)) = F.sign (i,j)
  · exact Or.inl (show extend F a (orig n (F.var (i,j))) = bit (F.sign (i,j)) by
      simp [extend,orig,t])
  exact Or.inr (Or.inl (Bool.eq_false_iff.mpr (mt (copy F a i j).mp t)))

theorem recover (a : Assignment (width n v)) (i : Fin n)
    (h : ∀ u, (clause F i u).trueAt a) : CubicHP.Clause.TrueAt F (project n a) i := by
  obtain ⟨j,e⟩ := (one i a).mp (h (.inl 0))
  refine ⟨j,?_⟩
  have u := h (.inr (j,0))
  have z := h (.inr (j,1))
  have x : a (orig n (F.var (i,j))) = bit (F.sign (i,j)) := by
    by_contra bad
    have w : a (pad v i j) = false :=
      (u.resolve_left bad).resolve_left (fun l => Bool.false_ne_true (l.symm.trans e))
    have g : a (pad v i j) = true :=
      (z.resolve_left bad).resolve_left (fun l => Bool.false_ne_true (l.symm.trans e))
    exact Bool.false_ne_true (w.symm.trans g)
  exact (congrArg digit x).trans (back _)

theorem loss (a : Assignment (width n v)) :
    (CubicHP.Clause.failures F (project n a)).card ≤ (failures (formula F) a).card := by
  let f := fun r => ((row n).symm r).1
  have sub : CubicHP.Clause.failures F (project n a) ⊆ (failures (formula F) a).image f := by
    intro i m
    by_contra g
    apply (mem_filter.mp m).2
    apply recover F a i
    intro u
    by_contra h
    exact g (mem_image.mpr ⟨row n (i,u),mem_filter.mpr ⟨mem_univ _,by rwa [atRow]⟩,
      by simp [f]⟩)
  exact (card_le_card sub).trans card_image_le

end TriAPX.Source.Packet
