module

public import SquareFold.DozenSingle
public import SquareFold.DozenGap15_4
public import SquareFold.DozenGap15_5
public import SquareFold.DozenGap16_4
public import SquareFold.DozenGap16_5

/-! At eight representatives choose five and three, or four
and four. With fifteen midpoints the tied case needs a guard. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V P Q : Finset ℤ} {u a c : ℤ}

def DozenCrowd (n m r s : ℕ) : Prop :=
  ((n = 15 ∧ 30 ≤ m) ∨ (n = 16 ∧ 29 ≤ m)) ∧ 3 ≤ r ∧ 3 ≤ s ∧ 8 ≤ r+s

theorem Frame.dozen_start (p : Frame b U V a) (z : Limited b 11)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q)
    (ord : Q.card ≤ P.card) (many : DozenCrowd V.card U.card P.card Q.card)
    (clean : V.card = 15 → P.card+Q.card = 8 → Clear b.n U (P ∪ Q)) : False := by
  unfold DozenCrowd at many
  obtain ⟨v,g⟩ := p.index (h.sub h.first) rfl
  have win := g.windows z (by omega)
  have e := g.rank 0 (by omega)
  rw [g.start] at e
  have l := h.lower k o
  have total := g.total
  have zero := g.zero
  by_cases long : 5 ≤ P.card
  · have start := (g.run (i := 4) h (by omega)).2
    obtain ⟨hi,second⟩ := g.run (i := 2) k (by omega)
    rw [e,zero_add] at start
    rcases many.1 with ⟨n,_⟩|⟨n,_⟩
    · rw [n] at win total
      exact win.dozen15_5 (by omega) start (by omega) (by omega) second
    rw [n] at win total
    exact win.dozen16_5 (by omega) start (by omega) (by omega) second
  have start := (g.run (i := 3) h (by omega)).2
  obtain ⟨hi,second⟩ := g.run (i := 3) k (by omega)
  rw [e,zero_add] at start
  rcases many.1 with ⟨n,_⟩|⟨n,_⟩
  · have open0 := g.guard_zero z (by omega) (clean n (by omega)) (Finset.mem_union_left _ h.first)
    rw [n] at open0 total
    exact open0.dozen15_4 (by omega) start (by omega) (by omega) second
  rw [n] at win total
  exact win.dozen16_4 (by omega) start (by omega) (by omega) second

theorem Frame.dozen_oriented (p : Frame b U V u) (z : Limited b 11)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q ∨ Before Q P)
    (ord : Q.card ≤ P.card) (many : DozenCrowd V.card U.card P.card Q.card)
    (clean : V.card = 15 → P.card+Q.card = 8 → Clear b.n U (P ∪ Q)) : False := by
  obtain ⟨fr,r,t,d⟩ := p.orient h k o
  have hp : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have hq : (turn b Q a).card = Q.card := p.right.roll_card b.pos k.sub _
  have hu : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have hv : (turn b V a).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  apply fr.dozen_start z r t d
  · rwa [hp,hq]
  · rwa [hp,hq,hu,hv]
  rw [hp,hq,hv]
  intro n e
  have j := (clean n e).roll_at a
  simpa only [turn,Finset.image_union] using j

theorem Frame.dozen (p : Frame b U V u) (z : Limited b 11)
    (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q)
    (many : DozenCrowd V.card U.card P.card Q.card)
    (clean : V.card = 15 → P.card+Q.card = 8 → Clear b.n U (P ∪ Q)) : False := by
  rcases le_total Q.card P.card with l|l
  · exact p.dozen_oriented z h k (.inl o) l many clean
  apply p.dozen_oriented z k h (.inr o) l (by unfold DozenCrowd at *; omega)
  rw [add_comm Q.card P.card,Finset.union_comm]
  exact clean

end SquareFold.Swing.Arcs
