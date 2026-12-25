module

public import SquareFold.CloseSingle
public import SquareFold.CloseExtra
public import SquareFold.CloseGap17_4
public import SquareFold.CloseGap17_5
public import SquareFold.CloseGap16_4
public import SquareFold.CloseGap16_5
public import SquareFold.CloseGap16_6
public import SquareFold.CloseGap15_5
public import SquareFold.CloseGap15_6
public import SquareFold.CloseGap15_7

/-! Convert the odd-target exclusions for two empty slot intervals
into bounds on the total number of represented midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V P Q : Finset ℤ} {u a c : ℤ}
  {n m r s j : ℕ}

def StopTwo (n m r s : ℕ) : Prop :=
  ∀ {x y : ℕ → ℕ} {i : ℕ}, CloseWindows x y n 12 → x 0 + m ≤ x n →
    x (r-1) = x 0 → r ≤ i → i ≤ n-s → x (i+(s-1)) = x i → False

theorem Frame.no_two (p : Frame b U V u) (z : Low b 12)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q ∨ Before Q P)
    (size : V.card = n) (many : 12 < n) (big : m ≤ U.card)
    (stop : StopTwo n m r s) (left : r ≤ P.card) (right : s ≤ Q.card) : False := by
  obtain ⟨fr,t,l,ord⟩ := p.orient h k o
  have len := p.right.roll_card b.pos (Finset.Subset.refl _) a
  have first := p.right.roll_card b.pos h.sub a
  have second := p.right.roll_card b.pos k.sub a
  have total := p.left.roll_card b.pos (Finset.Subset.refl _) a
  obtain ⟨v,g⟩ := fr.index (t.sub t.first) (len.trans size)
  have win := g.close_windows z many
  have e := g.rank 0 (by omega)
  rw [g.start] at e
  have lim := t.lower l ord
  have u1 := Finset.card_pos.mpr (show P.Nonempty from ⟨_,h.first⟩)
  have u2 := Finset.card_pos.mpr (show Q.Nonempty from ⟨_,k.first⟩)
  change (turn b P a).card = P.card at first
  change (turn b Q a).card = Q.card at second
  have start := (g.run (i := r-1) t (by omega)).2
  obtain ⟨hi,last⟩ := g.run (i := s-1) l (by omega)
  rw [e,zero_add] at start
  apply stop win _ start _ _ last
  · rw [g.zero,g.total,zero_add]
    exact total.symm ▸ big
  · omega
  omega

def TwoBounds (n m j : ℕ) :=
  (n = 17 ∧ 31 ≤ m ∧ j = 7) ∨
  (n = 17 ∧ 30 ≤ m ∧ j = 8) ∨
  (n = 16 ∧ 31 ≤ m ∧ j = 7) ∨
  (n = 15 ∧ 32 ≤ m ∧ j = 8)

theorem Frame.sum_order (p : Frame b U V u) (z : Low b 12)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q ∨ Before Q P)
    (ord : Q.card ≤ P.card) (size : TwoBounds V.card U.card j) :
    P.card + Q.card ≤ j := by
  rcases size with ⟨n,m,rfl⟩|⟨n,m,rfl⟩|⟨n,m,rfl⟩|⟨n,m,rfl⟩
  · have cap := p.close_reps z h n (by omega) (by decide) (j := 4) (m := 31) CloseWindows.g13_17_31
    have e4 : 4 ≤ P.card → 4 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 4) (s := 4) CloseWindows.gap17_4
    grind only
  · have cap := p.close_reps z h n (by omega) (by decide) (j := 5) (m := 30) CloseWindows.g13_17_30
    have e5 : 5 ≤ P.card → 4 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 5) (s := 4) CloseWindows.gap17_5
    grind only
  · have cap := p.close_reps z h n (by omega) (by decide) (j := 6) (m := 30) CloseWindows.g13_16_30
    have e4 : 4 ≤ P.card → 4 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 4) (s := 4) CloseWindows.gap16_4
    have e5 : 5 ≤ P.card → 3 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 5) (s := 3) CloseWindows.gap16_5
    have e6 : 6 ≤ P.card → 2 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 6) (s := 2) CloseWindows.gap16_6
    grind only
  · have cap := p.close_reps z h n (by omega) (by decide) (j := 7) (m := 31) CloseWindows.g13_15_31
    have e5 : 5 ≤ P.card → 4 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 5) (s := 4) CloseWindows.gap15_5
    have e6 : 6 ≤ P.card → 3 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 6) (s := 3) CloseWindows.gap15_6
    have e7 : 7 ≤ P.card → 2 ≤ Q.card → False :=
      p.no_two z h k o n (by decide) m (r := 7) (s := 2) CloseWindows.gap15_7
    grind only

theorem Frame.close_sum (p : Frame b U V u) (z : Low b 12)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q)
    (size : TwoBounds V.card U.card j) : P.card + Q.card ≤ j := by
  rcases le_total Q.card P.card with ord|ord
  · exact p.sum_order z h k (.inl o) ord size
  rw [Nat.add_comm]
  exact p.sum_order z k h (.inr o) ord size

end SquareFold.Swing.Arcs
