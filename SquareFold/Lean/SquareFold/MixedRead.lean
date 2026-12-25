module

public import SquareFold.MixedWindows

/-! Identify positions in a common circuit starting at a given
physical cut. The shift of the partner row by one extra circuit
keeps even a cut in the padding inside the enumeration. -/
@[expose] public section
namespace SquareFold.Mixed
open Swing
variable {u y z P : ℤ} {x v : ℕ → ℤ} {i : ℕ} {U V G : Finset ℤ}

def Fits (P u : ℤ) (U : Finset ℤ) := ∀ x ∈ U, u < x+P ∧ x < u+P

def lift (P u y : ℤ) := roll P u y + P

theorem Fits.range (h : Fits P u U) (m : y ∈ U) :
    u+P ≤ lift P u y ∧ lift P u y < u+2*P := by
  have := h _ m
  unfold lift roll
  split <;> omega

theorem lift_mod (P u y : ℤ) : lift P u y % P = y % P := by
  unfold lift roll
  split <;> simp only [Int.add_emod_right]

theorem lift_card (h : Tight P V) (pos : 0 < P) (s : G ⊆ V) (u : ℤ) :
    (G.image (lift P u)).card = G.card := by
  apply Finset.card_image_of_injOn
  intro y i z j eq
  have m : y%P = z%P := by rw [← lift_mod P u y,eq,lift_mod]
  rcases lt_trichotomy y z with k|k|k
  · exact (diff_mod k (h.room pos (s j) (s i)) m).elim
  · exact k
  exact (diff_mod k (h.room pos (s i) (s j)) m.symm).elim

theorem Listing.recover (p : Listing P U x) (h : Fits P u U) (k : ℕ)
    (lo : u+P ≤ x k) (hi : x k < u+2*P) :
    x k ∈ U.image (lift P u) := by
  have m := p.mem (k%U.card) (Nat.mod_lt _ p.pos)
  have g := h.range m
  refine Finset.mem_image.mpr ⟨_,m,?_⟩
  have e : lift P u (x (k%U.card)) % P = x k%P := by
    rw [lift_mod]
    conv => rhs; rw [p.lap k,Int.add_mul_emod_self_left]
  rcases lt_trichotomy (lift P u (x (k%U.card))) (x k) with l|l|l
  · exact (diff_mod l (by omega) e).elim
  · exact l
  exact (diff_mod l (by omega) e.symm).elim

noncomputable def Listing.view (q : Listing P V v) (u : ℤ) (i : ℕ) :=
  v (q.toLine.cut u + V.card + i)

theorem Listing.view_mono (q : Listing P V v) (u : ℤ) : StrictMono (q.view u) :=
  (q.toLine.offset _).increasing

theorem Listing.locate (q : Listing P V v) (h : Fits P u V) (m : y ∈ V) :
    ∃ i, i < V.card ∧ q.view u i = lift P u y := by
  let r := Arcs.count V y
  let k := q.toLine.cut u
  have pos : r < V.card := Finset.mem_range.mp (Arcs.count_mem m)
  have base : v r = y := q.at_rank m
  have lower : k ≤ r ↔ u ≤ y := by rw [← base]; exact q.toLine.cut_le
  have upper : k ≤ r+V.card := q.toLine.cut_le.mpr
    (by rw [q.period,base]; exact (h y m).1.le)
  by_cases l : y < u
  · refine ⟨r+V.card-k,by omega,?_⟩
    change v (k+V.card+(r+V.card-k)) = _
    rw [show k+V.card+(r+V.card-k) = r+V.card+V.card by omega,
      q.period,q.period,base,lift,roll,ite_eq_left l]
  refine ⟨r-k,by omega,?_⟩
  change v (k+V.card+(r-k)) = _
  rw [show k+V.card+(r-k) = r+V.card by omega,q.period,base,lift,roll,ite_eq_right l]

end SquareFold.Mixed
