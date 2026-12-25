module

public import SquareFold.CloseDouble

/-! Choose the starting midpoint using one designated group. Retain
the same change of coordinates on all other bins and their unions. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)
variable {w : Word} {b : Board w} {U V A B C : Finset ℤ} {n i j L : ℕ}
  {u : ℤ} {v : ℕ → ℤ}

theorem Bunch.origin (a : Bunch b U V A u) (p : Frame b U V u)
    (size : V.card = n) (pos : 1 < n) :
    ∃ (S T : Finset ℤ) (t : ℤ) (v : ℕ → ℤ) (R : Finset ℤ → Finset ℤ),
      S.card = U.card ∧ Indexed b S T t n v ∧
      (∀ D ⊆ U, (R D).card = D.card) ∧
      (∀ D E, R (D ∪ E) = R D ∪ R E) ∧
      Placed b S T (R A) v 0 ∧
      ∀ D, Bunch b U V D u → ∃ i, i < n ∧ Placed b S T (R D) v i := by
  obtain ⟨t,lo,hi,after⟩ := a.cut
  let V' := turn b V t
  let U' := turn b U t
  have f := p.rot lo hi
  have eq : V'.card = n := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans size
  let e := V'.max' (Finset.card_pos.mp (by omega))
  have em : e ∈ V' := V'.max'_mem _
  have ex := f.tokens e em
  let S := turn b U' e
  let T := turn b V' e
  let R := fun D => turn b (turn b D t) e
  have q := f.rot ex.1 ex.2
  have en : e ∈ T := Finset.mem_image.mpr ⟨_,em,by simp [roll]⟩
  have sz : T.card = n := (f.right.roll_card b.pos (Finset.Subset.refl _) _).trans eq
  obtain ⟨v,g⟩ := q.index en sz
  have card : ∀ D ⊆ U, (R D).card = D.card := fun D sub =>
    (f.left.roll_card b.pos (Finset.image_mono _ sub) _).trans (p.left.roll_card b.pos sub _)
  have moved (D : Finset ℤ) (d : Bunch b U V D u) : Bunch b S T (R D) e :=
    (d.turned p ⟨lo,hi⟩).turned f ex
  have a' := moved A a
  refine ⟨S,T,e,v,R,card U (Finset.Subset.refl _),g,card,?_,⟨a'.sub,a'.clear,?_⟩,?_⟩
  · intro D E
    simp only [R,turn,Finset.image_union]
  · intro x m
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp m
    have left : e < y := by
      obtain ⟨z,l,rfl⟩ := Finset.mem_image.mp k
      obtain ⟨r,h,h'⟩ := Finset.mem_image.mp em
      rw [← h']
      exact after z l r h
    have high := g.lt (i := 0) (j := 1) (by decide) pos.le
    rw [g.start] at high ⊢
    rw [roll,ite_eq_right left.not_gt]
    refine ⟨left,?_⟩
    obtain ⟨r,h,r'⟩ := Finset.mem_image.mp (g.mem 1 pos)
    have := Finset.le_max' V' r h
    change r ≤ e at this
    have := f.tokens _ h
    have := f.sites y (Finset.image_mono _ a.sub k)
    change y < v 1
    unfold roll at r'
    split at r' <;> omega
  intro D d
  have r := moved D d
  obtain ⟨i,hi,slot⟩ := r.slot g (by omega)
  exact ⟨i,hi,r.sub,r.clear,slot⟩

def PairCase (n a L : ℕ) :=
  (n = 16 ∧ 32 ≤ a ∧ L = 13) ∨ (n = 16 ∧ 31 ≤ a ∧ L = 15) ∨
  (n = 15 ∧ 32 ≤ a ∧ L = 17)

theorem Indexed.union_two (p : Indexed b U V u n v) (z : Low b 12)
    (c : PairCase n U.card L) (a : Placed b U V A v 0) (d : Placed b U V B v i)
    (hi : i < n) (maxi : B.card ≤ A.card) : (A ∪ B).card ≤ L := by
  have sum := Finset.card_union_le A B
  rcases c with ⟨rfl,big,rfl⟩|⟨rfl,big,rfl⟩|⟨rfl,big,rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl|lo
    · have := p.peak16 z (by omega) (a.merge d)
      omega
    exact sum.trans ((p.pair16 z (by omega) a d lo hi maxi).2 big)
  · rcases Nat.eq_zero_or_pos i with rfl|lo
    · have := p.peak16 z big (a.merge d)
      omega
    have := (p.pair16 z big a d lo hi maxi).1
    omega
  rcases Nat.eq_zero_or_pos i with rfl|lo
  · have := p.peak15 z big (a.merge d)
    omega
  exact sum.trans (p.pair15 z big a d lo hi maxi)

theorem Frame.two_bunches (p : Frame b U V u) (z : Low b 12)
    (c : PairCase V.card U.card L) (a : Bunch b U V A u) (d : Bunch b U V B u) :
    (A ∪ B).card ≤ L := by
  have ordered {X Y} (r : Bunch b U V X u) (s : Bunch b U V Y u) (le : Y.card ≤ X.card) :
      (X ∪ Y).card ≤ L := by
    obtain ⟨S,T,t,v,R,sz,g,card,un,h,place⟩ := r.origin p rfl (by unfold PairCase at c; omega)
    obtain ⟨i,hi,q⟩ := place Y s
    rw [← card _ (Finset.union_subset r.sub s.sub),un]
    exact g.union_two z (by rw [sz]; exact c) h q hi (by rw [card _ s.sub,card _ r.sub]; exact le)
  rcases le_total A.card B.card with le|le
  · rw [Finset.union_comm]
    exact ordered d a le
  exact ordered a d le

end SquareFold.Swing.Arcs
