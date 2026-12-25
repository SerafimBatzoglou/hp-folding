module

public import SquareFold.MixedPeriod

/-! A mixed instance in two ordered rows. The partner row starts
one circuit later so all cut counts have nonnegative indices. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP SquareFold.Units Alignment Swing
open Sites (Board)
variable {w : Word} {b : Board w} {S U V : Finset ℤ} {x v : ℕ → ℤ}
  {f : ℕ → Bool} {a n i j : ℕ} {A B D : Finset (Idx w)} {rev : Bool}

structure Rows (b : Board w) (S : Finset ℤ) (a n : ℕ) (x v : ℕ → ℤ)
    (f : ℕ → Bool) : Prop where
  centers : Line b.n a x
  partners : Line b.n n v
  start : x 0 ≤ v 0 - 2
  repeatFlag : ∀ i, f (i+n) = f i
  left : ∀ i, b.hit (x i)
  right : ∀ i, Hit b false (f i) (v i)
  mark : ∀ i, f i = true → v i % b.n ∈ residues b.n S
  parity : ∀ i j, (x i - v j)%2 = 0

theorem Line.even_lap {t : ℤ} (h : t%2 = 0) (k : ℕ) : (t * (k:ℤ))%2 = 0 := by
  rw [Int.mul_emod,h,zero_mul,Int.zero_emod]

theorem build_rows (s : Sides A B) (l : A ⊆ D) (r : B ⊆ D)
    (C : U ⊆ X rev (centers A)) (T : V ⊆ tokens rev B)
    (p : Listing (Sites.period w) U x) (q : Listing (Sites.period w) V v) (h : ℕ) :
    Rows (Sites.board rev D) (V ∩ singles rev B) U.card V.card x
      (fun i => v (h+V.card+i))
      (fun i => decide (v ((h+V.card+i)%V.card) ∈ singles rev B)) := by
  have m (i : ℕ) := C (p.mem (i%U.card) (Nat.mod_lt _ p.pos))
  have t (i : ℕ) := T (q.mem (i%V.card) (Nat.mod_lt _ q.pos))
  have ev := (Sites.board rev D).even
  change Sites.period w%2 = 0 at ev
  refine ⟨p.toLine,q.toLine.offset _,?_,?_,?_,?_,?_,?_⟩
  · have bound := cross s (C (p.mem 0 p.pos)) (T (q.mem 0 q.pos))
    have e := q.toLine.increasing.monotone (show 0+V.card ≤ h+V.card+0 by omega)
    rw [q.period] at e
    omega
  · intro i
    rw [← add_assoc,Nat.add_mod_right]
  · intro i
    have base : (Sites.board rev D).hit (x (i%U.card)) := by
      obtain ⟨u,k,e⟩ := Finset.mem_image.mp (m i)
      rw [← e]
      exact Sites.physical rev (l (center_sub A k))
    have z := Swing.Near.hit_move base (-(i/U.card:ℕ) : ℤ)
    rw [mul_neg,sub_neg_eq_add] at z
    rw [p.lap i]
    exact z
  · intro i
    let j := h+V.card+i
    have z := site_move (token_hit r (t j)) (-(j/V.card:ℕ) : ℤ)
    rw [mul_neg,sub_neg_eq_add] at z
    have eq : v j = v (j%V.card) + (Sites.board rev D).n * (j/V.card:ℕ) := q.lap _
    rw [← eq] at z
    exact z
  · intro i e
    let j := h+V.card+i
    refine Finset.mem_image.mpr ⟨v (j%V.card),Finset.mem_inter.mpr ⟨q.mem _ (Nat.mod_lt _ q.pos),of_decide_eq_true e⟩,?_⟩
    change v (j%V.card) % Sites.period w = v j % Sites.period w
    conv => rhs; rw [q.lap j,Int.add_mul_emod_self_left]
  intro i j
  let k := h+V.card+j
  have := (cross s (m i) (t k)).1
  have := Line.even_lap ev (i/U.card)
  have := Line.even_lap ev (k/V.card)
  change (x i-v k)%2 = 0
  rw [p.lap i,q.lap k]
  omega

theorem tight_centers (s : Sides A B) (rev : Bool) :
    Tight (Sites.period w) (X rev (centers A)) := by
  intro x p y q lt
  have space := s.spaced rev _ p _ q lt
  obtain ⟨_,l,_⟩ := s
  have := evenSpace_X ((center_sub A).trans l) rev _ p _ q
  exact ⟨⟨space,by omega⟩,
      same_room p q⟩

end SquareFold.Mixed
