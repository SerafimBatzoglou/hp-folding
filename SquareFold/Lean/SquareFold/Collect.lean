module

public import SquareFold.CreditStack

/-! At the outermost layer, close both caps, test the opening rung
exactly once and collect the certified score in the actual word. -/
@[expose] public section
namespace SquareFold.Rung.Layer
open SquareHP

variable {d e h x a c s : ℤ} {F I G J : Prop}
variable (p : Layer d e h x F I G J)

def point (c : ℤ) : ℕ := if 1 < c then 1 else 0

theorem paid_closed {w : Word} (t : Finset (Idx w))
    (ha : 0 < a) (hc : 0 < c) (oa : a%2=1) (oc : c%2=1)
    (room : (w.length:ℤ) ≤ d+c+e+a)
    (start : 0 ≤ s) (stop : s < d+c+e+a)
    (first : Present t (d+c+e+a) s 0)
    (last : Present t (d+c+e+a) s (d+c+e))
    {k : ℕ} (pay : p.Pays (d+c+e+a) (d+c+e) (Present t (d+c+e+a) s) k) :
    k + point a ≤ paid (p.toFold w s ha hc oa oc room start stop) t := by
  obtain ⟨S,hS,claims⟩ := pay
  let cycle := p.close ha hc oa oc
  have valid (z : ℤ × ℤ) (hz : z ∈ S) : cycle.Claim t s z.1 z.2 := by
    have r := claims z hz
    refine ⟨r.h₁,r.h₂,r.inner,r.outer,?_⟩
    change Adj (p.closedPath a c z.1) (p.closedPath a c z.2)
    rw [p.closed_place hc r.fst,p.closed_place hc r.snd]
    exact r.adj
  unfold point
  split
  · have l := p.left.span
    have r := p.right.span
    have outside : (0,d+c+e) ∉ S := by
      intro z
      have bad := (claims _ z).new
      dsimp only at bad
      omega
    have good : cycle.Claim t s 0 (d+c+e) := by
      refine ⟨first,last,by omega,by omega,?_⟩
      change Adj (p.closedPath a c 0) (p.closedPath a c (d+c+e))
      rw [p.closed_inside a (by omega),p.closed_inside a le_rfl,p.arch_first,p.arch_last hc]
      decide
    refine le_trans ?_ (cycle.paid_claims t room start stop (insert (0,d+c+e) S) ?_)
    · rw [Finset.card_insert_of_notMem outside]
      omega
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact good
    exact valid z hz
  · exact hS.trans (cycle.paid_claims t room start stop S valid)

/-- The terminal rung has contact value one unless it is the unit
cap itself. Attach its pair only after proving the bonus set avoids it. -/
theorem finish_layer {n R : ℤ} {M : ℤ → Prop}
    (room : d+e < R) (outer : R < n) (left : M d) (right : M (R-e))
    (S : Finset (ℤ × ℤ)) (bonus : ∀ z ∈ S, p.Earn n R M z)
    (fresh : (d,R-e) ∉ S) : p.Pays n R M (S.card + point (R-d-e)) := by
  have a := p.left.span
  have b := p.right.span
  unfold point
  split
  · refine ⟨insert (d,R-e) S,by rw [Finset.card_insert_of_notMem fresh],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · refine ⟨?_,?_,Or.inl a,left,right,?_,?_,?_⟩
      · unfold onArms; dsimp only; omega
      · unfold onArms; dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only
        rw [p.left_place _ le_rfl,p.right_place room le_rfl,
          show R-(R-e)=e by omega]
        exact p.last_rung
    exact bonus _ hz
  · exact ⟨S,le_rfl,bonus⟩

theorem basic {n R : ℤ} {M : ℤ → Prop}
    (room : d+e < R) (outer : R < n) (left : M d) (right : M (R-e)) :
    p.Pays n R M (point (R-d-e)) := by
  simpa only [Finset.card_empty,zero_add] using
    p.finish_layer room outer left right ∅ (by simp) (by simp)

end SquareFold.Rung.Layer
