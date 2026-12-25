module

public import SquareFold.MixedCharge
public import SquareFold.ArcIndices

/-! Lift an ordered set to an infinite sequence, with no change
of origin needed when a matching crosses the first copy. -/
@[expose] public section
namespace SquareFold.Mixed
open Swing Swing.Arcs
variable {P : ℤ} {a i j : ℕ} {U : Finset ℤ} {x : ℕ → ℤ}

structure Line (P : ℤ) (a : ℕ) (x : ℕ → ℤ) : Prop where
  pos : 0 < a
  period : ∀ i, x (i+a) = x i + P
  gap : ∀ {i j}, i < j → x i + 4 ≤ x j

structure Listing (P : ℤ) (U : Finset ℤ) (x : ℕ → ℤ) extends Line P U.card x where
  mem : ∀ i, i < U.card → x i ∈ U
  rank : ∀ i, i < U.card → Arcs.count U (x i) = i
  lap : ∀ i, x i = x (i % U.card) + P * (i / U.card : ℕ)

theorem listing (h : Tight P U) (hp : 4 ≤ P) (a : 0 < U.card) :
    ∃ x, Listing P U x := by
  have all (i : ℕ) := count_surj (U := U) (Nat.mod_lt i a)
  choose f mem rank using all
  have eq {i j : ℕ} (e : i%U.card = j%U.card) : f i = f j := by
    rcases lt_trichotomy (f i) (f j) with l|l|l
    · have z := count_lt (mem i) l
      rw [rank,rank,e] at z
      omega
    · exact l
    have z := count_lt (mem j) l
    rw [rank,rank,e] at z
    omega
  let x := fun i => f i + P * (i / U.card : ℕ)
  have first (i : ℕ) (hi : i < U.card) : x i = f i := by simp only [x,Nat.div_eq_of_lt hi,Nat.cast_zero,mul_zero,add_zero]
  have wrap (i : ℕ) : x (i+U.card) = x i+P := by
    simp only [x,eq (Nat.add_mod_right i U.card),Nat.add_div_right _ a,Nat.cast_add,Nat.cast_one,
      mul_add,mul_one,add_assoc]
  refine ⟨x,⟨a,wrap,?_⟩,fun i hi => (first i hi).symm ▸ mem i,?_,?_⟩
  · intro i j ij
    by_cases same : i / U.card = j / U.card
    · have l : i%U.card < j%U.card := by
        have g := Nat.div_add_mod i U.card
        rw [same] at g
        have := Nat.div_add_mod j U.card
        omega
      have lt : f i < f j := by
        by_contra! k
        have z := count_le U k
        rw [rank,rank] at z
        omega
      have := (h _ (mem i) _ (mem j) lt).1.1
      simp only [x,same]
      omega
    have m : i/U.card+1 ≤ j/U.card :=
      (Nat.div_le_div_right ij.le).lt_of_ne same
    have z := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr m) (by omega : 0 ≤ P)
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at z
    have room : f i+4 ≤ f j+P := by
      rcases lt_or_ge (f j) (f i) with l|l
      · exact (h _ (mem j) _ (mem i) l).2
      omega
    unfold x
    omega
  · intro i hi
    rw [first _ hi,rank,Nat.mod_eq_of_lt hi]
  intro i
  rw [first _ (Nat.mod_lt _ a),eq (Nat.mod_mod i U.card)]

theorem Listing.at_rank (p : Listing P U x) {z : ℤ} (m : z ∈ U) :
    x (Arcs.count U z) = z := by
  have i := Finset.mem_range.mp (count_mem m)
  have r := p.rank _ i
  rcases lt_trichotomy (x (Arcs.count U z)) z with l|l|l
  · have := count_lt (p.mem _ i) l
    omega
  · exact l
  have := count_lt m l
  omega

namespace Line
variable (p : Line P a x)
include p

theorem increasing : StrictMono x := fun _ _ h => by have := p.gap h; omega

theorem offset (d : ℕ) : Line P a (fun i => x (d+i)) :=
  ⟨p.pos,fun i => by rw [← Nat.add_assoc,p.period],
    fun h => p.gap (Nat.add_lt_add_left h _)⟩

theorem unbounded (z : ℤ) : ∃ i, z ≤ x i := by
  have bound (i : ℕ) : x 0+i ≤ x i := by
    induction i with
    | zero => simp
    | succ i ih => have := p.gap (show i < i+1 by omega); omega
  exact ⟨(z-x 0).toNat,by have := bound (z-x 0).toNat; omega⟩

noncomputable def cut (z : ℤ) := Nat.find (p.unbounded z)

theorem at_cut (z : ℤ) : z ≤ x (p.cut z) := Nat.find_spec (p.unbounded z)

theorem cut_le {z : ℤ} : p.cut z ≤ i ↔ z ≤ x i :=
  ⟨fun h => (p.at_cut z).trans (p.increasing.monotone h),fun h => Nat.find_min' _ h⟩

theorem cut_period {z : ℤ} (h : x 0 ≤ z) :
    p.cut (z+P) = p.cut z + a := by
  have l : a ≤ p.cut (z+P) := by
    have := p.at_cut (z+P)
    have e := p.period 0
    exact p.increasing.le_iff_le.mp (by rw [zero_add] at e; omega)
  apply le_antisymm
  · rw [p.cut_le,p.period]
    exact add_le_add_left (p.at_cut z) P
  have r := p.at_cut (z+P)
  conv at r =>
    rhs
    arg 1
    rw [← Nat.sub_add_cancel l]
  rw [p.period] at r
  have := p.cut_le.mpr (by omega : z ≤ x (p.cut (z+P)-a))
  omega

end Line
end SquareFold.Mixed
