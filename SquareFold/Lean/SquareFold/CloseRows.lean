module

public import SquareFold.CloseTurn

/-! A block has full spacing internally. Between the two blocks
we may approach within two on the side entering a center. -/
@[expose] public section
namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {n d : ℤ} {A B C D : Finset ℤ}

structure Row (b : Board w) (i : Bool) (A : Finset ℤ) : Prop where
  tight : Tight b.n A
  hits : ∀ x ∈ A, Hit b i x

def Ahead (d : ℤ) (A B : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x+d ≤ y ∧ (y-x)%2 = 0

theorem Row.up (h : Row b i A) : Row b i (shift b.n A) := by
  constructor
  · intro x m y k lt
    obtain ⟨x',u,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨y',v,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨⟨_,_⟩,_⟩ := h.tight _ u _ v (by omega)
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  intro x m
  obtain ⟨x',u,rfl⟩ := Finset.mem_image.mp m
  exact (h.hits _ u).plus

theorem Ahead.up (h : Ahead d A B) (n : ℤ) : Ahead d (shift n A) (shift n B) := by
  intro x m y k
  obtain ⟨x',u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨y',v,rfl⟩ := Finset.mem_image.mp k
  have := h _ u _ v
  omega

theorem Ahead.weaken (h : Ahead 4 A B) : Ahead 2 A B := by
  intro x m y k
  have := h _ m _ k
  omega

theorem Ahead.around (h : Ahead 4 B (shift n A)) :
    ∀ x ∈ A, ∀ y ∈ B, y+4 ≤ x+n := by
  intro x m y k
  exact (h y k _ (Finset.mem_image.mpr ⟨x,m,rfl⟩)).1

theorem close (a : Row b i A) (d : Row b (!i) D)
    (p : Ahead 2 A D) (q : Ahead 4 D (shift b.n A)) {m : Matchup} (j : m ∈ zipEnds i A D) :
    m.Close b := by
  obtain ⟨e,l,r⟩ := mem j
  exact ⟨by rw [e]; exact a.hits _ l,by rw [e]; exact d.hits _ r,p _ l _ r,q.around _ l _ r⟩

theorem ordered (a : Row b i A) (d : Row b (!i) D) :
    (zipEnds i A D).Pairwise Approach := by
  have sort : (zipEnds i A D).Pairwise (fun p q => p.x < q.x ∧ q.y < p.y) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro j k hj hk e
    rw [List.getElem_zip,List.getElem_zip]
    have z : (D.sort (· ≤ ·)).reverse.Pairwise (fun x y => y < x) :=
      List.pairwise_reverse.mpr D.sortedLT_sort.pairwise
    exact ⟨List.pairwise_iff_getElem.mp A.sortedLT_sort.pairwise _ _ _ _ e,
      List.pairwise_iff_getElem.mp z _ _ _ _ e⟩
  refine sort.imp_of_mem ?_
  intro _ _ m p q
  obtain ⟨⟨l,h⟩,_⟩ := a.tight _ (mem m).2.1 _ (mem p).2.1 q.1
  obtain ⟨⟨r,k⟩,_⟩ := d.tight _ (mem p).2.2 _ (mem m).2.2 q.2
  exact ⟨⟨by split <;> omega,h⟩,⟨by split <;> omega,k⟩,fun _ => ⟨l,r⟩⟩

def ChainSize (b : Board w) (k : ℕ) : Prop :=
  ∃ L : List Matchup, (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach ∧ L.length = k

theorem ChainSize.paid_bound {k : ℕ} (h : ChainSize b k) :
    ∃ f : Fold w, 2*(k:ℤ) ≤ 1 + paid f b.sites := by
  obtain ⟨L,h,g,rfl⟩ := h
  exact close_pay h g

theorem ChainSize.shorter {k r : ℕ} (h : ChainSize b k) (le : r ≤ k) :
    ChainSize b r := by
  obtain ⟨L,h,g,rfl⟩ := h
  refine ⟨L.take r,fun _ m => h _ (List.mem_of_mem_take m),g.sublist (List.take_sublist _ _),?_⟩
  rw [List.length_take,min_eq_left le]

theorem single (a : Row b i A) (d : Row b (!i) D)
    (p : Ahead 2 A D) (q : Ahead 4 D (shift b.n A)) :
    ChainSize b (min A.card D.card) :=
  ⟨_,fun _ j => close a d p q j,ordered a d,size i A D⟩

theorem draw (a : Row b i A) (u : Row b (!i) B) (c : Row b i C) (d : Row b (!i) D)
    (ab : Ahead (if i then 4 else 2) A B) (bc : Ahead 2 B C)
    (cd : Ahead (if i then 2 else 4) C D) (da : Ahead 4 D (shift b.n A))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) (hd : D.Nonempty) :
    ChainSize b (min A.card D.card + min B.card C.card) := by
  have ad : Ahead 2 A D := by
    obtain ⟨y,k⟩ := hb
    obtain ⟨z,l⟩ := hc
    intro x m t j
    have := ab _ m _ k
    have := bc _ k _ l
    have := cd _ l _ j
    split_ifs at * <;> omega
  have cb : Ahead 4 C (shift b.n B) := by
    obtain ⟨x,m⟩ := ha
    obtain ⟨t,j⟩ := hd
    intro z l s t'
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp t'
    have := ab _ m _ k
    have := bc _ k _ l
    have := cd _ l _ j
    have := da.around _ m _ j
    have := b.even
    split_ifs at * <;> omega
  have c' : Row b (!(!i)) C := by simpa
  have z : (zipEnds i A D ++ zipEnds (!i) B C).Pairwise Approach := by
    refine List.pairwise_append.mpr ⟨ordered a d,ordered u c',?_⟩
    intro x p y q
    obtain ⟨α,l,r⟩ := mem p
    obtain ⟨β,v,g⟩ := mem q
    have := ab _ l _ v
    have := cd _ g _ r
    unfold Approach
    rw [α,β]
    cases i <;> simp_all only [Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,
      ↓reduceIte,false_implies, and_true]
  refine ⟨_,fun _ j => (List.mem_append.mp j).elim
    (close a d ad da) (close u c' bc cb),z,?_⟩
  rw [List.length_append,size,size]

end SquareFold.Swing.Near
