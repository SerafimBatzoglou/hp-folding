module

public import SquareFold.SwingBound

/-! Lift the portion preceding a cut by one period. After lifting,
the split at the second boundary is an ordinary linear split. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP
open Sites (Board)

def roll (n u x : ℤ) := if x < u then x+n else x
def front (U : Finset ℤ) (v : ℤ) := U.filter (· < v)
def back (U : Finset ℤ) (v : ℤ) := U.filter (fun x => ¬x < v)

variable {w : Word} {b : Board w} {n u v x y : ℤ} {T U V : Finset ℤ} {i : Bool}

theorem split_card (U : Finset ℤ) (v : ℤ) :
    (front U v).card + (back U v).card = U.card :=
  Finset.card_filter_add_card_filter_not _

theorem split_at (U V : Finset ℤ) (v : ℤ) : Before (front U v) (back V v) :=
  fun _ p _ q => lt_of_lt_of_le (Finset.mem_filter.mp p).2 (le_of_not_gt (Finset.mem_filter.mp q).2)

theorem Tight.room (t : Tight n T) (j : 0 < n) (p : x ∈ T) (q : y ∈ T) : x < y+n := by
  rcases lt_or_ge y x with l|l
  · have := (t _ q _ p l).2
    omega
  omega

theorem Tight.rolled (t : Tight n T) (u : ℤ) (ev : n%2 = 0) :
    Tight n (T.image (roll n u)) := by
  have z := t.rotate ev (show front T u ⊆ T from Finset.filter_subset _ _)
    (show back T u ⊆ T from Finset.filter_subset _ _) (split_at _ _ _)
  have sub : T.image (roll n u) ⊆ back T u ∪ shift n (front T u) := by
    intro y i
    obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp i
    unfold roll
    split
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨a,by assumption⟩,rfl⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,by assumption⟩)
  exact fun _ p _ q => z _ (sub p) _ (sub q)

theorem Tight.roll_card (t : Tight n T) (j : 0 < n) (s : U ⊆ T) (u : ℤ) :
    (U.image (roll n u)).card = U.card := by
  apply Finset.card_image_of_injOn
  intro x a y g e
  have := t.room j (s a) (s g)
  have := t.room j (s g) (s a)
  unfold roll at e
  split_ifs at e <;> omega

theorem Group.rolled (g : Group b T i U) (u : ℤ) :
    Group b (T.image (roll b.n u)) i (U.image (roll b.n u)) := by
  refine ⟨Finset.image_mono _ g.1,?_⟩
  intro y hy
  obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp hy
  unfold roll
  split
  · exact (g.2 x m).plus
  exact g.2 x m

theorem Group.restrict (g : Group b T i U) (s : V ⊆ U) :
    Group b T i V := ⟨s.trans g.1,fun x m => g.2 x (s m)⟩

theorem two_blocks (t : Tight b.n T) (a : Group b T false V) (c : Group b T true U)
    (u v : ℤ)
    (f : Before (front (V.image (roll b.n u)) v) (front (U.image (roll b.n u)) v))
    (g : Before (back (V.image (roll b.n u)) v) (back (U.image (roll b.n u)) v)) :
    ∃ z : Fold w, ∀ W : ℤ, paid z b.sites < W → W ≤ 2*(V.card:ℤ) →
      (U.card:ℤ) ≤ allowance W V.card := by
  let X := U.image (roll b.n u)
  let Y := V.image (roll b.n u)
  have h : Four b false (T.image (roll b.n u)) (front Y v) (front X v) (back Y v) (back X v) :=
    ⟨t.rolled u b.even,(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),(a.rolled u).restrict (Finset.filter_subset _ _),
     (c.rolled u).restrict (Finset.filter_subset _ _),f,split_at _ _ _,split_at _ _ _,
     split_at _ _ _,split_at _ _ _,g⟩
  have z := h.pair_bound
  rw [← Nat.cast_add,← Nat.cast_add,split_card,split_card] at z
  unfold X Y at z
  rw [t.roll_card b.pos a.1,t.roll_card b.pos c.1] at z
  exact z

end SquareFold.Swing
