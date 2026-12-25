module

public import SquareFold.CloseWheel
public import SquareFold.ArcDistances

/-! A cleared group which follows every midpoint in one reading
occupies a single slot in any reading starting at a midpoint. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units
open Sites (Board)
variable {w : Word} {b : Board w} {U V A : Finset ℤ} {n h i : ℕ}
  {u a t : ℤ} {v : ℕ → ℤ}

structure Bunch (b : Board w) (U V A : Finset ℤ) (u : ℤ) : Prop where
  sub : A ⊆ U
  clear : Clear b.n A V
  cut : ∃ t, u ≤ t ∧ t < u+b.n ∧ ∀ x ∈ A, ∀ y ∈ V, roll b.n t y < roll b.n t x

theorem roll_twice {x : ℤ} (hx : u ≤ x ∧ x < u+b.n) (ht : u ≤ t ∧ t < u+b.n)
    (_ha : u ≤ a ∧ a < u+b.n) :
    roll b.n (roll b.n a t) (roll b.n a x) =
      roll b.n t x + (if t < a then b.n else 0) := by
  unfold roll
  split_ifs <;> omega

theorem Bunch.turned (r : Bunch b U V A u) (p : Frame b U V u)
    (ha : u ≤ a ∧ a < u+b.n) :
    Bunch b (turn b U a) (turn b V a) (turn b A a) a := by
  obtain ⟨t,h,k,c⟩ := r.cut
  refine ⟨Finset.image_mono _ r.sub,r.clear.roll_at (b := b) _,roll b.n a t,?_,?_,?_⟩
  · unfold roll; split <;> omega
  · unfold roll; split <;> omega
  intro x i y j
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨y,l,rfl⟩ := Finset.mem_image.mp j
  rw [roll_twice (p.tokens y l) ⟨h,k⟩ ha,roll_twice (p.sites x (r.sub m)) ⟨h,k⟩ ha]
  exact add_lt_add_left (c _ m _ l) _

theorem Bunch.slot (r : Bunch b U V A u) (p : Indexed b U V u n v) (pos : 0 < n) :
    ∃ i, i < n ∧ ∀ x ∈ A, v i < x ∧ x < v (i+1) := by
  obtain ⟨t,lo,hi,c⟩ := r.cut
  have origin : u ∈ V := p.start ▸ p.mem 0 pos
  rcases lo.eq_or_lt with rfl|lt
  · refine ⟨n-1,by omega,?_⟩
    intro x i
    have j := p.mem (n-1) (by omega)
    have k := c x i _ j
    have := p.sites x (r.sub i)
    rw [show n-1+1 = n by omega,p.last]
    rw [roll,roll,ite_eq_right (p.tokens _ j).1.not_gt,ite_eq_right this.1.not_gt] at k
    exact ⟨k,this.2⟩
  let j := count V t
  have hj : 0 < j := (Nat.zero_le _).trans_lt (count_lt origin lt)
  have cap : j ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq p.size
  have a : v (j-1) < t := by
    by_contra! bad
    have y := count_le V bad
    rw [p.rank _ (by omega)] at y
    unfold j at *
    omega
  have e : t ≤ v j := by
    rcases cap.eq_or_lt with eq|le
    · rw [eq,p.last]; exact hi.le
    by_contra! bad
    have y := count_lt (p.mem _ le) bad
    rw [p.rank _ cap] at y
    exact (lt_irrefl _ y)
  refine ⟨j-1,by omega,?_⟩
  intro x i
  have a0 := c _ i _ origin
  have b0 := c _ i _ (p.mem (j-1) (by omega))
  have := p.sites x (r.sub i)
  rw [show j-1+1 = j by omega]
  unfold roll at a0 b0
  split_ifs at * <;> omega

variable {S T D : Finset (Idx w)} {rev : Bool}

theorem one_bunch (s : Alignment.Sides S T) (d : Disjoint S T) (i : t ∈ armB rev T) :
    Bunch (Sites.board rev D) (X rev (centers S)) (mids rev T) (oneBin rev S T t) (start w rev) := by
  have a := inside (label_site i)
  refine ⟨Finset.image_mono _ Finset.inter_subset_left,
    fun _ m _ j => cross_gap s d (one_sub m) j,t-1,by omega,?_,?_⟩
  · change _ < start w rev + Sites.period w
    omega
  intro x m y j
  exact before_bin d i (Finset.image_mono _ Finset.inter_subset_right m) j

theorem bin_loss (rev : Bool) (S T : Finset (Idx w)) (t : ℤ) :
    (outX rev S T t:ℤ) ≤ (oneBin rev S T t).card + lost S T := by
  let P := partX rev S T t
  have sub : P ⊆ isolated S T := Finset.filter_subset _ _
  have rem : P \ centers S ⊆ isolated S T \ centers S :=
    fun _ j => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp j).1,(Finset.mem_sdiff.mp j).2⟩
  have := Finset.card_le_card rem
  have e := Finset.card_sdiff_add_card_inter P (centers S)
  rw [Finset.inter_comm P] at e
  rw [oneBin,X_card]
  change (P.card:ℤ) ≤ ((centers S ∩ P).card:ℤ) + _
  unfold lost
  omega

end SquareFold.Swing.Arcs
