module

public import SquareHP.MarkEnvelope

/-! Inside a mobile piece the signed longitudinal displacement from
    ideal tangency is exactly the number of joints times a constant. -/
@[expose] public section
namespace SquareHP.Rails

def Size.extraStep (s : Size) : ℤ := 5*(s.wNat:ℤ) + 118*93

namespace Size.Plan
variable (P : Plan) {j n : ℕ}

theorem inside_next (v : j+1 < P.size.groups) (m : P.internal j) :
    P.centerX 10 (j+1) = P.centerX 10 j + P.z 10 j + P.z 10 (j+1) + P.size.extraStep := by
  have e := P.center_advance (l := 10) (j := j) v.le
  rw [e,P.mobile_time m]
  unfold extraStep
  omega

theorem piece_coordinates (valid : j+n < P.size.groups) (r : ℕ → ℤ)
    (rad : ∀ g, g ≤ n → (P.z 10 (j+g):ℤ) = r g)
    (move : ∀ g, g < n → P.internal (j+g)) :
    P.centerX 10 (j+n) = P.centerX 10 j - r 0 + Strip.extent r n + r n +
      n*P.size.extraStep := by
  induction n with
  | zero => rw [Strip.extent_zero,Nat.cast_zero,zero_mul,Nat.add_zero]; omega
  | succ n ih =>
    have e := ih (by omega) (fun g h => rad g (by omega)) (fun g h => move g (by omega))
    have u := P.inside_next (j := j+n) (by omega) (move n (by omega))
    rw [rad n (by omega),Nat.add_assoc,rad (n+1) le_rfl,e] at u
    rw [Strip.extent_succ,Nat.cast_succ,add_mul,one_mul]
    exact u.trans (by omega)

end Size.Plan

namespace Instance
variable (A : Instance) {i k n : ℕ}

theorem original_center (h : i ∈ A.stock.I) (m : n < A.stock.len i) :
    A.plan.centerX 10 (A.start i+n) =
      A.plan.centerX 10 (A.start i) - A.stock.rad i 0 + Strip.extent (A.stock.rad i) n +
        A.stock.rad i n + n*A.s.extraStep :=
  A.plan.piece_coordinates (A.catalog.valid h m) (A.stock.rad i)
    (fun _ g => A.at_piece h (g.trans_lt m))
    (fun _ g => A.printed.movement i h _ (by omega))

theorem destination_center (h : i ∈ A.stock.T) (l : k ∈ A.stock.T) (m : n < 5) :
    (A.render i k).centerX 10 (A.start i+n) =
      (A.render i k).centerX 10 (A.start i) - A.stock.rad k 0 +
        Strip.extent (A.stock.rad k) n + A.stock.rad k n + n*A.s.extraStep := by
  have v := A.token_valid h
  apply (A.render i k).piece_coordinates (j := A.start i) (n := n)
    (show A.start i+n < A.s.groups by omega)
  · intro g e
    rw [A.render_rad i l g (by omega),Strip.Inventory.rad,
      ite_eq_right (A.fixed.outside (Finset.mem_union_left _ l)),ite_eq_left l]
    rfl
  intro g e
  exact A.render_joint i l g (by omega)

end Instance
end SquareHP.Rails
