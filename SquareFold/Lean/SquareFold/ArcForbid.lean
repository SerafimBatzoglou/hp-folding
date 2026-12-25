module

public import SquareFold.ArcRuns

/-! Rotate to the first midpoint of each group. The two intervening
rank differences add to 18, so one of them is at most nine. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V P Q : Finset ℤ} {u a c : ℤ}

theorem Frame.limit (p : Frame b U V a) (z : Short b) (many : 34 ≤ U.card)
    (n : V.card = 18) (h : Cluster U V P a) (k : Cluster U V Q c)
    (o : Before P Q) (q : 4 ≤ Q.card) :
    P.card ≤ 5 ∧ (5 ≤ P.card → 5 ≤ Q.card → 10 ≤ count V c) := by
  obtain ⟨v,g⟩ := p.index (h.sub h.first) n
  have s := g.stops z many
  have e := g.rank 0 (by decide)
  rw [g.start] at e
  have l := h.lower k o
  constructor
  · by_contra! no
    have r := (g.run (i := 5) h no).2
    rw [e,zero_add] at r
    obtain ⟨hi,t⟩ := g.run (i := 3) k q
    exact s.six r (by omega) (by omega) t
  intro f j
  by_contra! no
  have r := (g.run (i := 4) h f).2
  rw [e,zero_add] at r
  exact s.five r (by omega) (by omega) (g.run (i := 4) k j).2

theorem Frame.orient (p : Frame b U V u) (h : Cluster U V P a) (k : Cluster U V Q c)
    (o : Before P Q ∨ Before Q P) :
    Frame b (turn b U a) (turn b V a) a ∧
    Cluster (turn b U a) (turn b V a) (turn b P a) a ∧
    Cluster (turn b U a) (turn b V a) (turn b Q a) (roll b.n a c) ∧
    Before (turn b P a) (turn b Q a) := by
  have m := p.tokens _ (h.sub h.first)
  have fr := p.rot m.1 m.2
  have r := h.rolled (t := a) p (fun x i => by have := h.lo x i; omega)
  rw [show roll b.n a a = a by simp [roll]] at r
  have t := k.rolled (t := a) p (by
    intro y j
    rcases o with o|o
    · have := o _ h.first _ j
      have := o _ h.first _ k.first
      omega
    have := o _ j _ h.first
    have := o _ k.first _ h.first
    omega)
  have ord : Before (turn b P a) (turn b Q a) := by
    intro x i y j
    obtain ⟨x',l,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨y',d,rfl⟩ := Finset.mem_image.mp j
    have := h.lo _ l
    have := p.right.room b.pos (h.sub l) (k.sub d)
    unfold roll
    rcases o with o|o
    · have := o _ l _ d
      split_ifs <;> omega
    have := o _ d _ h.first
    split_ifs <;> omega
  exact ⟨fr,r,t,ord⟩

theorem Frame.cut_limit (p : Frame b U V u) (z : Short b) (many : 34 ≤ U.card)
    (n : V.card = 18) (h : Cluster U V P a) (k : Cluster U V Q c)
    (o : Before P Q ∨ Before Q P) (q : 4 ≤ Q.card) :
    P.card ≤ 5 ∧ (5 ≤ P.card → 5 ≤ Q.card →
      10 ≤ count (turn b V a) (roll b.n a c)) := by
  obtain ⟨fr,r,t,ord⟩ := p.orient h k o
  have ul : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  have vl : (turn b V a).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) _
  have pl : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have ql : (turn b Q a).card = Q.card := p.right.roll_card b.pos k.sub _
  have j := fr.limit z (by omega) (by omega) r t ord (by omega)
  rwa [pl,ql] at j

theorem Frame.distances (p : Frame b U V u) (i : a ∈ V) (j : c ∈ V) (ac : a < c) :
    count (turn b V a) (roll b.n a c) + count (turn b V c) (roll b.n c a) = V.card := by
  let D := fun x => a ≤ x ∧ x < c
  have l : front (turn b V a) (roll b.n a c) = turn b (V.filter D) a := by
    ext y
    simp only [front,turn,Finset.mem_filter,Finset.mem_image,D]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,lt⟩
      have := p.right.room b.pos j h
      refine ⟨x,⟨h,?_⟩,rfl⟩
      unfold roll at lt
      split_ifs at lt <;> omega
    rintro ⟨x,⟨h,k⟩,rfl⟩
    refine ⟨⟨x,h,rfl⟩,?_⟩
    unfold roll
    split_ifs <;> omega
  have r : front (turn b V c) (roll b.n c a) = turn b (V.filter fun x => ¬ D x) c := by
    ext y
    simp only [front,turn,Finset.mem_filter,Finset.mem_image,D]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,lt⟩
      refine ⟨x,⟨h,?_⟩,rfl⟩
      unfold roll at lt
      split_ifs at lt <;> omega
    rintro ⟨x,⟨h,k⟩,rfl⟩
    have := p.right.room b.pos h i
    refine ⟨⟨x,h,rfl⟩,?_⟩
    unfold roll
    split_ifs <;> omega
  rw [count,count,l,r,turn,turn,p.right.roll_card b.pos (Finset.filter_subset _ _),
    p.right.roll_card b.pos (Finset.filter_subset _ _)]
  exact Finset.card_filter_add_card_filter_not _

theorem Frame.forbid (p : Frame b U V u) (z : Short b) (many : 34 ≤ U.card)
    (n : V.card = 18) (h : Cluster U V P a) (k : Cluster U V Q c)
    (o : Before P Q) (l : 4 ≤ P.card) (r : 4 ≤ Q.card)
    (sum : 10 ≤ P.card + Q.card) : False := by
  obtain ⟨f,g⟩ := p.cut_limit z many n h k (.inl o) r
  obtain ⟨i,j⟩ := p.cut_limit z many n k h (.inr o) l
  have := p.distances (h.sub h.first) (k.sub k.first) (o _ h.first _ k.first)
  have := g (by omega) (by omega)
  have := j (by omega) (by omega)
  omega

end SquareFold.Swing.Arcs
