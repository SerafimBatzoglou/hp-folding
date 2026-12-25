module

public import SquareFold.ArcRuns

/-! At a boundary whose midpoint is four away from every center,
one of the two trimming losses disappears. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)

variable {w : Word} {b : Board w} {U V : Finset ℤ}
  {a c d e u : ℤ} {top : ℕ}
def OpenAt (U : Finset ℤ) (y : ℤ) : Prop :=
  ∀ x ∈ U, x+4 ≤ y ∨ y+4 ≤ x

theorem trim_one (t : Tight b.n U) (h : OpenAt U a ∨ OpenAt U c) :
    (span U a c).card ≤ (core U a c).card+1 := by
  have one (j : ℤ) : (span U j (j+4)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x i y k
    obtain ⟨m,g,h⟩ := Finset.mem_filter.mp i
    obtain ⟨p,l,r⟩ := Finset.mem_filter.mp k
    rcases lt_trichotomy x y with e|e|e
    · have := (t _ m _ p e).1.1
      omega
    · exact e
    have := (t _ p _ m e).1.1
    omega
  suffices ∃ j, span U a c ⊆ core U a c ∪ span U j (j+4) by
    obtain ⟨j,sub⟩ := this
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl (one j)))
  rcases h with l|r
  · refine ⟨c-4,fun x m => ?_⟩
    obtain ⟨i,j,k⟩ := Finset.mem_filter.mp m
    have := l x i
    simp only [span,core,Finset.mem_union,Finset.mem_filter,i,true_and]
    omega
  refine ⟨a,fun x m => ?_⟩
  obtain ⟨i,j,k⟩ := Finset.mem_filter.mp m
  have := r x i
  simp only [span,core,Finset.mem_union,Finset.mem_filter,i,true_and]
  omega

theorem Frame.single_core (p : Frame b U V u) (z : Limited b top)
    (lo : u ≤ a) (ac : a < c) (hi : c ≤ u+b.n)
    (many : top+1 ≤ (outside V a c).card) : (core U a c).card ≤ top := by
  let A := core U a c
  let D := outside V a c
  have last : ∀ y ∈ D, u ≤ y ∧ (y ≤ a ∨ c ≤ y) :=
    fun _ m => ⟨(p.tokens _ (Finset.mem_filter.mp m).1).1,(Finset.mem_filter.mp m).2⟩
  have clear : Clear b.n A D :=
    core_clear p.tokens p.parity lo hi (fun y m => (last y m).2) (Finset.filter_subset _ _)
  obtain ⟨tight,l,r⟩ := p.join (A := A) (B := D) (Finset.filter_subset _ _) (Finset.filter_subset _ _) clear
  have first : ∀ x ∈ A, a < x ∧ x < c := by
    intro x m
    obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m
    omega
  have g := l.rolled (a+1)
  rw [fixed b (a := a) (fun x m => (first x m).1)] at g
  let T := (A ∪ D).image (roll b.n (a+1))
  have h : Four b true T A ∅ ∅ (D.image (roll b.n (a+1))) := by
    refine ⟨tight.rolled _ b.even,g,(r.rolled _).restrict (Finset.empty_subset _),
      g.restrict (Finset.empty_subset _),r.rolled _,?_,?_,
      across (fun x m => (first x m).2) last ac hi,?_,?_,?_⟩ <;> simp [Before]
  have size := z h
  rw [tight.roll_card b.pos r.1] at size
  change A.card ≤ top
  change top+1 ≤ D.card at many
  omega

theorem Frame.two_core (p : Frame b U V u) (z : Limited b top) (lo : u ≤ a)
    (ac : a < c) (cd : c ≤ d) (de : d < e) (hi : e ≤ u+b.n)
    {l k : ℕ} (size : l ≤ (middle V c d).card) (rest : top+1 ≤ l + (outside V a e).card)
    (choice : k = l ∨ k+l = top+1) :
    (core U a c).card < k ∨ (core U d e).card + k ≤ top := by
  have clear : Clear b.n (core U a c) (middle V c d ∪ outside V a e) := by
    apply core_clear p.tokens p.parity lo (cd.trans (de.le.trans hi)) _ (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro y m
    rcases Finset.mem_union.mp m with i|i
    · exact Or.inr (Finset.mem_filter.mp i).2.1
    have := (Finset.mem_filter.mp i).2
    omega
  have clear' : Clear b.n (core U d e) (middle V c d ∪ outside V a e) := by
    apply core_clear p.tokens p.parity _ hi _ (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · omega
    intro y m
    rcases Finset.mem_union.mp m with i|i
    · exact Or.inl (Finset.mem_filter.mp i).2.2
    have := (Finset.mem_filter.mp i).2
    omega
  have bill := p.pair z ac cd de hi (A := core U a c) (C := core U d e)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun x m => by obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m; omega)
    (fun x m => by obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m; omega)
    (fun x m => (Finset.mem_union.mp m).elim (clear x) (clear' x))
  omega

end SquareFold.Swing.Arcs
