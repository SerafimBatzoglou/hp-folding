module

public import SquareFold.ArcDrawing

/-! Two center intervals and their complementary midpoint arcs. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)

def middle (V : Finset ℤ) (c d : ℤ) := V.filter fun x => c ≤ x ∧ x ≤ d
def outside (V : Finset ℤ) (a e : ℤ) := V.filter fun x => x ≤ a ∨ e ≤ x

structure Frame {w : Word} (b : Board w) (U V : Finset ℤ) (u : ℤ) : Prop where
  left : Tight b.n U
  right : Tight b.n V
  center : Group b U true U
  partner : Group b V false V
  parity : ∀ x ∈ U, ∀ y ∈ V, (x-y)%2 = 0
  sites : ∀ x ∈ U, u ≤ x ∧ x < u+b.n
  tokens : ∀ y ∈ V, u ≤ y ∧ y < u+b.n

variable {w : Word} {b : Board w} {U V A B C D : Finset ℤ}
  {a c d e u : ℤ} {top : ℕ}

theorem Frame.join (p : Frame b U V u) (l : A ⊆ U) (r : B ⊆ V)
    (clear : Clear b.n A B) :
    Tight b.n (A ∪ B) ∧ Group b (A ∪ B) true A ∧ Group b (A ∪ B) false B :=
  ⟨clear.tight (fun _ i _ j => p.left _ (l i) _ (l j))
    (fun _ i _ j => p.right _ (r i) _ (r j)),
   ⟨Finset.subset_union_left,fun _ m => p.center.2 _ (l m)⟩,
   ⟨Finset.subset_union_right,fun _ m => p.partner.2 _ (r m)⟩⟩

theorem Frame.single (p : Frame b U V u) (z : Limited b top)
    (lo : u ≤ a) (ac : a < c) (hi : c ≤ u+b.n)
    (many : top+1 ≤ (outside V a c).card) : (span U a c).card ≤ top+2 := by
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
  have k : (span U a c).card ≤ A.card + 2 := trim p.left _ _
  change top+1 ≤ D.card at many
  omega

theorem Frame.pair (p : Frame b U V u) (z : Limited b top)
    (ac : a < c) (cd : c ≤ d) (de : d < e) (hi : e ≤ u+b.n)
    (sub : A ⊆ U) (sec : C ⊆ U)
    (first : ∀ x ∈ A, a < x ∧ x < c) (third : ∀ x ∈ C, d < x ∧ x < e)
    (clear : Clear b.n (A ∪ C) (middle V c d ∪ outside V a e)) :
    let B := middle V c d
    let D := outside V a e
    min A.card D.card + min B.card C.card ≤ top ∧
      min A.card B.card + min D.card C.card ≤ top := by
  intro B D
  have v : B ∪ D ⊆ V := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨tight,l,r⟩ := p.join (Finset.union_subset sub sec) v clear
  obtain ⟨D',eq,h⟩ := arrange (A := A) (B := B) (C := C) (D := D) tight
    (l.restrict Finset.subset_union_left) (r.restrict Finset.subset_union_left)
    (l.restrict Finset.subset_union_right) (r.restrict Finset.subset_union_right)
    ((ac.trans_le cd).trans de) hi cd first (fun _ m => (Finset.mem_filter.mp m).2) third
    (fun _ m => ⟨(p.tokens _ (Finset.mem_filter.mp m).1).1,(Finset.mem_filter.mp m).2⟩) ac de
  simpa only [eq] using z.both h

theorem Frame.crossed (p : Frame b U V u) (z : Limited b top) (lo : u ≤ a)
    (ac : a < c) (cd : c ≤ d) (de : d < e) (hi : e ≤ u+b.n)
    (sub : A ⊆ U) (first : ∀ x ∈ A, a < x ∧ x < c)
    (clear : Clear b.n A (middle V c d ∪ outside V a e))
    {l k : ℕ} (size : l ≤ (middle V c d).card) (rest : top+1 ≤ l + (outside V a e).card)
    (choice : k = l ∨ k+l = top+1) (lim : l ≤ top) :
    A.card < k ∨ (span U d e).card ≤ top+2-k := by
  let D := middle V c d ∪ outside V a e
  have right : Clear b.n (core U d e) D := by
    apply core_clear p.tokens p.parity _ hi _ (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · omega
    intro y m
    rcases Finset.mem_union.mp m with i|i
    · exact Or.inl (Finset.mem_filter.mp i).2.2
    have := (Finset.mem_filter.mp i).2
    omega
  have all : Clear b.n (A ∪ core U d e) D := by
    intro x m
    exact (Finset.mem_union.mp m).elim (clear x) (right x)
  have bill := p.pair z ac cd de hi sub (C := core U d e) (Finset.filter_subset _ _) first
    (fun x m => by obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m; omega) all
  have := trim p.left d e
  omega

theorem Frame.two (p : Frame b U V u) (z : Limited b top) (lo : u ≤ a)
    (ac : a < c) (cd : c ≤ d) (de : d < e) (hi : e ≤ u+b.n)
    {l k : ℕ} (size : l ≤ (middle V c d).card) (rest : top+1 ≤ l + (outside V a e).card)
    (choice : k = l ∨ k+l = top+1) (lim : l ≤ top) :
    (span U a c).card ≤ k+1 ∨ (span U d e).card ≤ top+2-k := by
  have clear : Clear b.n (core U a c) (middle V c d ∪ outside V a e) := by
    apply core_clear p.tokens p.parity lo (cd.trans (de.le.trans hi)) _ (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro y m
    rcases Finset.mem_union.mp m with i|i
    · exact Or.inr (Finset.mem_filter.mp i).2.1
    have := (Finset.mem_filter.mp i).2
    omega
  have := p.crossed z lo ac cd de hi (A := core U a c) (Finset.filter_subset _ _)
    (fun x m => by obtain ⟨_,i,j⟩ := Finset.mem_filter.mp m; omega) clear size rest choice lim
  have := trim p.left a c
  omega

end SquareFold.Swing.Arcs
