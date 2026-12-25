module

public import SquareFold.ArcForbid
public import SquareFold.WideGap20_6
public import SquareFold.WideGap20_7
public import SquareFold.WideGap21_6
public import SquareFold.WideGap22_6

/-! Read first from the larger group. Eleven represented midpoints
include either six plus five, or seven plus four. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V P Q : Finset ℤ} {u a c : ℤ}

def Crowded (n m r s : ℕ) : Prop :=
  (n = 20 ∧ 39 ≤ m ∧ 4 ≤ r ∧ 4 ≤ s ∧ 11 ≤ r+s) ∨
  (n = 21 ∧ 38 ≤ m ∧ 5 ≤ r ∧ 5 ≤ s ∧ 11 ≤ r+s) ∨
  (n = 22 ∧ 39 ≤ m ∧ 5 ≤ r ∧ 5 ≤ s ∧ 11 ≤ r+s)

theorem Frame.wide_start (p : Frame b U V a) (z : Limited b 15)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q)
    (ord : Q.card ≤ P.card) (many : Crowded V.card U.card P.card Q.card) : False := by
  unfold Crowded at many
  obtain ⟨v,g⟩ := p.index (h.sub h.first) rfl
  have win := g.windows z (by omega)
  have e := g.rank 0 (by omega)
  rw [g.start] at e
  have l := h.lower k o
  have total := g.total
  have zero := g.zero
  by_cases short : Q.card ≤ 4
  · have n : V.card = 20 := by omega
    have start := (g.run (i := 6) h (by omega)).2
    obtain ⟨hi,second⟩ := g.run (i := 3) k (by omega)
    rw [e,zero_add] at start
    rw [n] at win total
    exact win.gap20_7 (by omega) start (by omega) (by omega) second
  have start := (g.run (i := 5) h (by omega)).2
  obtain ⟨hi,second⟩ := g.run (i := 4) k (by omega)
  rw [e,zero_add] at start
  rcases many with ⟨n,_⟩|⟨n,_⟩|⟨n,_⟩
  · rw [n] at win total
    exact win.gap20_6 (by omega) start (by omega) (by omega) second
  · rw [n] at win total
    exact win.gap21_6 (by omega) start (by omega) (by omega) second
  rw [n] at win total
  exact win.gap22_6 (by omega) start (by omega) (by omega) second

theorem Frame.wide_oriented (p : Frame b U V u) (z : Limited b 15)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q ∨ Before Q P)
    (ord : Q.card ≤ P.card) (many : Crowded V.card U.card P.card Q.card) : False := by
  obtain ⟨fr,r,t,d⟩ := p.orient h k o
  apply fr.wide_start z r t d
  · rw [turn,turn,p.right.roll_card b.pos h.sub,p.right.roll_card b.pos k.sub]
    exact ord
  rw [turn,turn,turn,turn,p.right.roll_card b.pos h.sub,p.right.roll_card b.pos k.sub,
    p.left.roll_card b.pos (Finset.Subset.refl _),p.right.roll_card b.pos (Finset.Subset.refl _)]
  exact many

theorem Frame.wide (p : Frame b U V u) (z : Limited b 15)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q)
    (many : Crowded V.card U.card P.card Q.card) : False := by
  rcases le_total Q.card P.card with l|l
  · exact p.wide_oriented z h k (.inl o) l many
  exact p.wide_oriented z k h (.inr o) l (by unfold Crowded at *; omega)

end SquareFold.Swing.Arcs
