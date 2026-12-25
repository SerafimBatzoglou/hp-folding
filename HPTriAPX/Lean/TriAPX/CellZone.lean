module
public import TriAPX.CellPlug

/-! Exterior to the leg a high run is still on its baseline. Interior
to the leg it has reached the raised level. Use strict nesting to
separate every two rows, including sites on the legs themselves. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Cell
variable {P : Dimensions} (W : Cell P) {z : Site}

def Zone (d h : ℤ) : Prop :=
  d ≤ half P ∧ (d = half P → h = W.y) ∧
  W.y ≤ h ∧ h ≤ W.mid+W.height ∧
  (W.high = true → (W.leg < d → h = W.y) ∧ (d < W.leg → W.mid ≤ h))

def holds (z : Site) := W.Zone |z.1-W.c| z.2

theorem sideZone {d h : ℤ} (s : W.Side d h) : W.Zone d h := by
  refine ⟨s.2.1,(W.ends s).2,?_⟩
  have u := s.2.2
  have := W.scale.2.2.1
  have := W.heightPos
  unfold mid
  cases e : W.high <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,
    false_implies,true_implies,and_true] at u ⊢ <;> omega

theorem armZone (t : Bool) (m : (W.arm t).visits z) : W.holds z := by
  have h := W.armSites t m
  have d := h.1
  have := W.near.1
  have a : distX W.c t z.1 = |z.1-W.c| := by
    rw [abs_eq_max_neg]
    unfold distX at d ⊢
    split_ifs at d ⊢ <;> omega
  rw [a] at h
  exact W.sideZone h

theorem Plug.zone {W : Cell P} (B : W.Plug) (m : B.run.visits z) : W.holds z := by
  rcases B.pieces m with (a|a)|a
  · exact W.armZone false a
  · have l := B.sites a
    have t := W.near
    have k : |z.1-W.c| < W.leg := by omega
    have h : W.y ≤ W.mid := by
      have := W.scale.2.2.1
      unfold mid
      split <;> omega
    exact ⟨(k.trans t.2.2.2.2).le,fun e => (ne_of_lt (k.trans t.2.2.2.2) e).elim,
      h.trans l.2.1,l.2.2.1,fun _ => ⟨fun g => (k.asymm g).elim,fun _ => l.2.1⟩⟩
  exact W.armZone true a

theorem range (h : W.holds z) :
    4*|z.1-W.c| ≤ P.step ∧ W.y ≤ z.2 ∧
    (if W.high then z.2 ≤ P.top else z.2 ≤ -2*P.M-2*P.T) := by
  have t := P.rowHeights (W.r.valid.2.trans (Nat.le_succ _))
  have a : |z.1-W.c| ≤ P.step/4 := h.1
  refine ⟨by omega,h.2.2.1,?_⟩
  have v := h.2.2.2.1
  unfold mid height y b at v
  split_ifs at v ⊢ <;> omega

theorem lower {V : Cell P} (lt : W.r.i < V.r.i) (same : W.high = V.high)
    {d u v : ℤ} (a : W.Zone d u) (b₀ : V.Zone d v) : v < u := by
  have z := P.stacked lt
  have s := b₀.2.2.2.1
  have t := a.2.2.1
  cases e : W.high
  · have p := same.symm.trans e
    simp only [mid,height,p,Bool.false_eq_true,ite_false,add_zero] at s
    exact (s.trans_lt z.1).trans_le t
  have p := same.symm.trans e
  have l : V.leg < W.leg := by unfold leg; omega
  rcases lt_or_ge d W.leg with h|h
  · have r := (a.2.2.2.2 e).2 h
    simp only [mid,height,p,e,ite_true] at r s
    exact (s.trans_lt z.2).trans_le r
  rw [(b₀.2.2.2.2 p).1 (l.trans_le h)]
  exact (lt_of_le_of_lt (le_add_of_nonneg_right (show 0 ≤ P.layer by have := P.layerFit; omega))
    z.1).trans_le t

end TriAPX.Patch.Dimensions.Cell
