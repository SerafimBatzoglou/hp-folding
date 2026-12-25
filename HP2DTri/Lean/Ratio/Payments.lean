module
public import Ratio.Validation

/-! Every lane has its own paying edge. The score offset of 174 cancels
between two present entries. Absent entries cannot supply even the largest
allowed single-step credit. -/
@[expose] public section
namespace Ratio.Lanes.Matrix

variable {D : Matrix} (h : D.Checked)
include h

theorem payment {i t : ℕ} {k : Flag} {x : Fin D.W.size}
    (bounded : Bounded D.W.size t 511) (large : 98 ≤ get t x.val)
    {ws : List ℕ} (ok : ws.all (matchesEdge i k))
    (on : bit (D.payments t ws) x.val) :
    ∃ j v y, Pack.mobile.edge i k j v ∧ D.entry x j = some y ∧
      (get t x.val : ℤ) ≤ 14*v + y + 174 := by
  induction ws with
  | nil =>
    rw [payments,bit_meets (fill_bound (by decide) (by decide) _) bounded x.isLt,
      get_fill (by decide) _ _ x.isLt] at on
    omega
  | cons w ws ih =>
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨edge,cap⟩ := matchesEdge_ok pass
    have b := h.bounded (target w)
    rw [payments,bit_or,Bool.or_eq_true] at on
    rcases on with one|more
    · rw [reward,bit_meets (plus_bound b (by omega)) bounded x.isLt,
        plus_const b (by omega) x.isLt] at one
      have ne : get (D.read (target w)) x.val ≠ 0 := by omega
      refine ⟨_,_,(get (D.read (target w)) x.val : ℤ) - 174,edge,?_,by omega⟩
      simp [entry,decode,ne]
    · exact ih rest more

theorem transferred :
    h.profiles.Transfer 14 (fun k x => 5 * price k (h.profiles.positive x)) := by
  intro k x i z e
  change D.entry (h.wiring.next k x) i = some z at e
  obtain ⟨hi,ne,rfl⟩ := Checked.present e
  obtain ⟨p,_,paid⟩ := h.inside hi
  have lower := (proper_gap p (h.wiring.next k x).isLt).resolve_left ne
  obtain ⟨offers,all⟩ := Bool.and_eq_true_iff.mp (paid k)
  have cost := h.wiring.total (h.bounded i) k x
  have large : 98 ≤ get (D.W.due (D.read i) k) x.val := by
    have := price_ge k (D.W.pos x)
    omega
  obtain ⟨j,v,y,edge,entry,amount⟩ := payment h (x := x)
    (h.wiring.due_bound (h.bounded i) k) large offers (all_bits all x.val x.isLt)
  refine ⟨j,v,y,edge,entry,?_⟩
  change (get (D.read i) (h.wiring.next k x).val : ℤ) - 174 + 5 * price k (D.W.pos x)
    ≤ (14 : ℕ) * (v : ℤ) + y
  omega

theorem universal : h.profiles.Universal where
  check := transferred h
  initial x := by
    have b : Bounded D.W.size (D.read 0) 511 :=
      fun i hi => (h.bounded 0 i hi).trans (by decide)
    have on := all_bits h.initial x.val x.isLt
    rw [bit_meets b (fill_bound (by decide) (by decide) _) x.isLt,
      get_fill (by decide) _ _ x.isLt] at on
    refine ⟨(get (D.read 0) x.val : ℤ)-174,?_,by omega⟩
    change D.entry x 0 = _
    rw [entry,decode,ite_eq_right (by omega)]

end Ratio.Lanes.Matrix
