module

public import CubicHP.ExtraLong

/-! Recombine the two short exits, genuine late starts and the table
of exceptional cases. Everything here is uniform over the fixed table. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open LocalPlan Weave Elastic.Extra

abbrev Rows := List (List Elastic.Route)

def extraPath (ts : Rows) (q d : ℕ) (u v : ℕ → ℕ) : Line :=
  if v (q+2)+1 = d then raisedPath d (q-1) q u v
  else if 4 ≤ u 0 then shallow d q (spareStart u) v
  else if v (q+2)+3 = d then shallow d (q-1) u v
  else longPath ts q d u v

noncomputable def extraSingle (ts : Rows) : Painter := fun c i h =>
  extraPath ts h (c.gap i) (c.earlyTime i) (c.lateTime i (h+3))

theorem extra_ok {ts : Rows} (a : Atlas ts) {H : ℕ → Prop} {q d : ℕ} {u v : ℕ → ℕ}
    (p : Samples H d q (q+3) u v) (l : 2 ≤ q) (b : q ≤ 28) :
    Template false false false d H (2*q+1) (extraPath ts q d u v) := by
  cases q with
  | zero => omega
  | succ n =>
    have s := Batch.of_samples (n := n) (m := n+3) p
    have h := p.early 0 (by omega)
    have := p.late (n+1+2) (by omega)
    have := p.parity
    unfold extraPath
    split
    · exact s.extraOne h.2.2 (by assumption)
    split
    · exact s.extraLate (by assumption) h.2.2 (show v (n+1+2)+3 ≤ d by omega)
    split
    · exact s.extraThree (by omega) h.2.2 (by omega) (by assumption)
    exact long_ok a ⟨p,l,b,by omega,by omega⟩

theorem extra_works {ts : Rows} (a : Atlas ts) : Works .extra (extraSingle ts) := by
  intro c z i h g _ _ _ _ p
  obtain ⟨l,b,r⟩ := p
  exact extra_ok a (r.samples g) l b

end CubicHP.Ratio.Single
