module

public import SquareFold.FinalEquality

/-! The stronger empty intervals at equality. The first and last
marked reference are four steps from every center, so even the
outer margins lie in the same empty interval of center ranks. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP Swing
open Sites (Board)
variable {w : Word} {b : Board w} {S G H : Finset ℤ} {x v : ℕ → ℤ} {f : ℕ → Bool}
  {a n i j k l r z : ℕ} {W : ℤ}

theorem RankSpan.wide (t : RankSpan x v n G i j) (u : Wide x G) (m : ℕ) :
    x m+4 ≤ v i ∨ v j+4 ≤ x m := by
  have := t.clear m
  have := u _ t.first_mem m
  have := u _ t.last_mem m
  omega

namespace Rows
variable (p : Rows b S a n x v f)
include p

theorem margin_clear {u d e : ℕ} (t : RankSpan x v n G i j) (h : Wide x G)
    (lo : i ≤ u+d) (hi : u+(d+e) ≤ j) :
    Firm (p.offset u).X (p.offset u).Y d e := by
  let m := (p.offset u).X d
  have low : v (u+d)-2 ≤ x m := p.centers.at_cut _
  apply (p.offset u).y_le.mpr
  change v (u+(d+e)) + margin (f (u+(d+e))) ≤ x m
  have := t.wide h m
  have := p.partners.increasing.monotone lo
  have := p.partners.increasing.monotone hi
  have := margins (f (u+(d+e)))
  omega

theorem margin_length (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (grid : FirmGrid n a k z) (t : RankSpan x v n G i j) (g : Wide x G) : j < i+z := by
  by_contra! bad
  have l := p.margin_clear (u := i) (d := 0) (e := z) t g (by omega) (by omega)
  exact grid.1 (p.offset i).wheel ((p.offset i).no_routes low len cost) l l

theorem margin_count (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (grid : FirmGrid n a k z) (u : Block x v n G) (v' : Block x v n H)
    (ord : Before G H) (g : Wide x G) (h : Wide x H) : G.card+H.card ≤ z := by
  by_cases ne : G.Nonempty
  · obtain ⟨i,j,t⟩ := u ne
    have short := p.margin_length low len cost grid t g
    have := t.count
    by_cases dh : H.Nonempty
    · obtain ⟨l,r,q⟩ := v' dh
      have sep := p.partners.increasing.lt_iff_lt.mp (ord _ t.last_mem _ q.first_mem)
      have := t.order
      have := q.count
      have := q.last
      by_contra! bad
      let e := j-i
      let m := l-j-1
      have em : e < z := by unfold e; omega
      apply grid.2 e em m (by unfold m; omega) (p.offset i).wheel
        ((p.offset i).no_routes low len cost)
      · exact p.margin_clear t g (by omega) (by unfold e; omega)
      exact p.margin_clear q h (by unfold e m; omega) (by unfold e m; omega)
    rw [Finset.not_nonempty_iff_eq_empty.mp dh,Finset.card_empty]
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
  by_cases dh : H.Nonempty
  · obtain ⟨l,r,q⟩ := v' dh
    have := p.margin_length low len cost grid q h
    have := q.count
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp dh,Finset.card_empty]
  omega

end Rows
end SquareFold.Mixed
