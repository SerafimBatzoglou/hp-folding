module

public import SquareFold.CloseCoalesce
public import SquareFold.CloseRank746
public import SquareFold.CloseRank764
public import SquareFold.CloseRank666

/-! From three distinct slot bounds to the union of any three
cleared groups, including empty or coincident groups. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C : Finset ℤ} {n i j L : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

theorem Indexed.triple16 (p : Indexed b U V u 16 v) (z : Low b 12) (big : 31 ≤ U.card)
    (a : Placed b U V A v 0) (d : Placed b U V B v i) (c : Placed b U V C v j)
    (lo : 0 < i) (mid : i < j) (hi : j < 16)
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (l : B.card ≤ A.card) (r : C.card ≤ A.card) :
    A.card + B.card + C.card ≤ 17 := by
  have cap := p.peak16 z big a
  by_cases x : 8 ≤ A.card
  · have := p.eight_small z big a d lo (mid.trans hi) x
    have := p.eight_small z big a c (lo.trans mid) hi x
    omega
  have f := p.three_slots z a d c lo mid hi ha hb hc
  have w := p.wheel z (by decide) (by decide)
  have h := p.peak z (by decide) (by decide) (by decide : 0 < 16) a.sub a.clear a.slot
  have k := p.peak z (by decide) (by decide) (mid.trans hi) d.sub d.clear d.slot
  have q := p.peak z (by decide) (by decide) hi c.sub c.clear c.slot
  by_contra! bad
  by_cases y : 7 ≤ A.card
  · by_cases b6 : 6 ≤ B.card
    · have c4 : 4 ≤ C.card := by omega
      exact w.three764 big mid hi (f.ok lo mid hi y b6 c4) (h.reduce y) (k.reduce b6) (q.reduce c4)
    have c6 : 6 ≤ C.card := by omega
    have b4 : 4 ≤ B.card := by omega
    exact w.three746 big mid hi (f.ok lo mid hi y b4 c6) (h.reduce y) (k.reduce b4) (q.reduce c6)
  have a6 : 6 ≤ A.card := by omega
  have b6 : 6 ≤ B.card := by omega
  have c6 : 6 ≤ C.card := by omega
  exact w.three666 big mid hi (f.ok lo mid hi a6 b6 c6) (h.reduce a6) (k.reduce b6) (q.reduce c6)

theorem Indexed.triple_order (p : Indexed b U V u n v) (z : Low b 12)
    (size : TripleCase n U.card L)
    (a : Placed b U V A v 0) (d : Placed b U V B v i) (c : Placed b U V C v j)
    (mid : i ≤ j) (hi : j < n)
    (l : B.card ≤ A.card) (r : C.card ≤ A.card) :
    (A ∪ B ∪ C).card ≤ L := by
  have pos : 0 < n := by omega
  rcases Nat.eq_zero_or_pos i with rfl|lo
  · exact p.two_relaxed z size (a.merge d) c pos hi
  rcases mid.eq_or_lt with rfl|lt
  · rw [Finset.union_assoc]
    exact p.two_relaxed z size a (d.merge c) pos hi
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,Finset.empty_union]
    exact p.two_relaxed z size d c (lt.trans hi) hi
  rcases B.eq_empty_or_nonempty with e|hb
  · rw [e,Finset.union_empty]
    exact p.two_relaxed z size a c pos hi
  rcases C.eq_empty_or_nonempty with e|hc
  · rw [e,Finset.union_empty]
    exact p.two_relaxed z size a d pos (lt.trans hi)
  have := Finset.card_union_le A B
  have := Finset.card_union_le (A ∪ B) C
  rcases size with ⟨rfl,big,rfl⟩|⟨rfl,big,rfl⟩
  · have := p.triple16 z big a d c lo lt hi ha hb hc l r
    omega
  have := p.triple15 z big a d c lo lt hi ha hb hc l r
  omega

theorem Frame.three_bunches (p : Frame b U V u) (z : Low b 12)
    (size : TripleCase V.card U.card L)
    (a : Bunch b U V A u) (d : Bunch b U V B u) (c : Bunch b U V C u) :
    (A ∪ B ∪ C).card ≤ L := by
  have ordered {X Y Z} (f : Bunch b U V X u) (s : Bunch b U V Y u) (k : Bunch b U V Z u)
      (l : Y.card ≤ X.card) (r : Z.card ≤ X.card) : (X ∪ Y ∪ Z).card ≤ L := by
    obtain ⟨S,T,t,v,R,sz,g,card,un,h,place⟩ := f.origin p rfl (by unfold TripleCase at size; omega)
    obtain ⟨i,h1,p1⟩ := place Y s
    obtain ⟨j,h2,p2⟩ := place Z k
    rw [← card _ (Finset.union_subset (Finset.union_subset f.sub s.sub) k.sub),un,un]
    have goal : TripleCase V.card S.card L := by rw [sz]; exact size
    have ml : (R Y).card ≤ (R X).card := by rw [card _ s.sub,card _ f.sub]; exact l
    have mr : (R Z).card ≤ (R X).card := by rw [card _ k.sub,card _ f.sub]; exact r
    rcases le_total i j with le|le
    · exact g.triple_order z goal h p1 p2 le h2 ml mr
    rw [Finset.union_assoc,Finset.union_comm (R Y),← Finset.union_assoc]
    exact g.triple_order z goal h p2 p1 le h1 mr ml
  by_cases h : C.card ≤ A.card ∧ B.card ≤ A.card
  · exact ordered a d c h.2 h.1
  by_cases k : A.card ≤ B.card ∧ C.card ≤ B.card
  · rw [Finset.union_comm A]
    exact ordered d a c k.1 k.2
  rw [Finset.union_comm,← Finset.union_assoc]
  exact ordered c a d (by omega) (by omega)

end SquareFold.Swing.Arcs
