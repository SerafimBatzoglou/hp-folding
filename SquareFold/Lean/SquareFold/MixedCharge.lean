module

public import SquareFold.MixedSites

/-! No two partner references in a legal nested list can use
the same residue. Count the singleton charge once per residue. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {L : List Pair} {p q : Pair} {x y n : ℤ}

def Pair.partner (p : Pair) := if p.direct then p.y else p.x

theorem diff_mod (lt : x < y) (room : y < x+n) : x%n ≠ y%n := by
  intro e
  have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
  omega

theorem Pair.Before.distinct (h : p.Before q) (i : p.Valid b) (j : q.Valid b) :
    p.partner % b.n ≠ q.partner % b.n := by
  have a := h.1.1
  have c := h.2.1
  have d := j.gap.1
  have e := i.room
  have bounds : p.x < q.partner ∧ q.partner < p.y ∧ p.y < p.x+b.n := by
    unfold partner
    split_ifs at * <;> omega
  unfold partner
  split
  · exact (diff_mod bounds.2.1 (by omega)).symm
  exact diff_mod bounds.1 (by omega)

def residues (n : ℤ) (S : Finset ℤ) := S.image (· % n)

theorem singles_le (S : Finset ℤ) (good : ∀ p ∈ L, p.Valid b)
    (order : L.Pairwise Pair.Before)
    (paid : ∀ p ∈ L, p.single = true → p.partner % b.n ∈ residues b.n S) :
    L.countP Pair.single ≤ S.card := by
  let R := (L.filter Pair.single).map (fun p => p.partner % b.n)
  have clean : R.Nodup := by
    apply List.pairwise_map.mpr
    exact (order.filter _).imp_of_mem fun i j h =>
      h.distinct (good _ (List.mem_filter.mp i).1) (good _ (List.mem_filter.mp j).1)
  have sub : R.toFinset ⊆ residues b.n S := by
    intro i hi
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact paid p (List.mem_filter.mp h).1 (List.mem_filter.mp h).2
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup clean] at bound
  simpa only [R,List.length_map,List.countP_eq_length_filter] using bound

theorem Low.exclude {W : ℤ} (low : Low b W) (S : Finset ℤ)
    (good : ∀ p ∈ L, p.Valid b) (order : L.Pairwise Pair.Before)
    (bill : ∀ p ∈ L, p.single = true → p.partner % b.n ∈ residues b.n S)
    (short : L.length ≤ 16) :
    4*(L.length:ℤ) < 2*W + S.card := by
  have h := low L short good order
  have := singles_le S good order bill
  unfold load at h
  omega

end SquareFold.Mixed
