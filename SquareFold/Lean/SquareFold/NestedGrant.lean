module

public import SquareFold.NestedLap
public import SquareFold.CloseArcs

/-! Every interval crossing a marked slot inherits the entire
cleared group in that slot, including after a change of cut. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near
open Sites (Board)

def gain (n a t i j : ℕ) :=
  if (i ≤ a ∧ a < j) ∨ (i ≤ a+n ∧ a+n < j) then t else 0

namespace Indexed
variable {w : Word} {b : Board w} {U V A : Finset ℤ} {u : ℤ} {v : ℕ → ℤ}
    {n a h i j top t : ℕ} (p : Indexed b U V u n v)
include p

theorem marked_core (r : Placed b U V A v a) (lo : i ≤ a) (hi : a < j) (last : j ≤ n) :
    A ⊆ core U (v i) (v j) := by
  intro x m
  obtain ⟨l,k⟩ := r.slot _ m
  have xl := (p.le lo (by omega)).trans_lt l
  have xr := k.trans_le (p.le hi last)
  have left := r.clear _ m _ (p.mem i (by omega))
  refine Finset.mem_filter.mpr ⟨r.sub m,by omega,?_⟩
  rcases last.lt_or_eq with lt|rfl
  · have := r.clear _ m _ (p.mem j lt)
    omega
  have := r.clear _ m _ (p.mem 0 (by omega))
  rw [p.start] at this
  rw [p.last]
  omega

theorem placed_pivot (r : Placed b U V A v a) (ha : a < n) (hh : h < n)
    (hi : i < n) (pos : h+i = a ∨ h+i = a+n) :
    Placed b (turn b U (v h)) (turn b V (v h)) (turn b A (v h)) (pivot b v n h) i := by
  refine ⟨Finset.image_mono _ r.sub,r.clear.roll_at (b := b) _,?_⟩
  intro x m
  obtain ⟨x,l,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨lo,up⟩ := r.slot _ l
  unfold pivot roll
  rcases pos with e|e
  · have lt := (p.le (show h ≤ a by omega) ha.le).trans_lt lo
    rw [← Nat.add_assoc,e,ite_eq_left ha,ite_eq_right lt.not_gt]
    refine ⟨lo,?_⟩
    split
    · exact up
    rw [show a+1-n = 0 by omega,p.start,← p.last,← show a+1 = n by omega]
    exact up
  have lt := up.trans_le (p.le (show a+1 ≤ h by omega) hh.le)
  rw [← Nat.add_assoc,e,ite_eq_right (show ¬a+n < n by omega),
    ite_eq_right (show ¬a+n+1 < n by omega),ite_eq_left lt,
    Nat.add_sub_cancel,show a+n+1-n = a+1 by omega]
  omega

theorem marked_grant (r : Placed b U V A v a) (ha : a < n) (hh : h < n) (cap : t ≤ A.card) :
    Grant (turn b U (v h)) (pivot b v n h) n (shiftGrant (gain n a t) h) := by
  intro i j lt hi
  have eq : (turn b A (v h)).card = A.card := p.left.roll_card b.pos r.sub _
  unfold shiftGrant gain
  split
  case isFalse => exact Nat.zero_le _
  rename_i e
  obtain ⟨k,lo,up,pos⟩ : ∃ k, i ≤ k ∧ k < j ∧ (h+k = a ∨ h+k = a+n) := by
    rcases e with e|e
    · exact ⟨a-h,by omega,by omega,by omega⟩
    exact ⟨a+n-h,by omega,by omega,by omega⟩
  have mark := p.placed_pivot r ha hh (up.trans_le hi) pos
  exact (cap.trans_eq eq.symm).trans
    (Finset.card_le_card ((p.pivoted hh).marked_core mark lo up hi))

theorem marked_routes (z : Low b top) (r : Placed b U V A v a) (ha : a < n) (cap : t ≤ A.card) :
    NoRoutes (lap n U.card (loadAt U v)) (lap n U.card (afterAt U v)) (gain n a t) n top :=
  p.no_routes z fun _ hh => p.marked_grant r ha hh cap

theorem plain_routes (z : Low b top) :
    NoRoutes (lap n U.card (loadAt U v)) (lap n U.card (afterAt U v)) (fun _ _ => 0) n top :=
  p.no_routes z fun _ _ _ _ _ _ => Nat.zero_le _

end Indexed
end SquareFold.Swing.Arcs
