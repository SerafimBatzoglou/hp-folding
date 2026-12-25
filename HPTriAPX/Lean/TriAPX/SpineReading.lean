module
public import TriAPX.RowSpine

/-! Transport traces with absolute times through both kinds of pieces
of the alternating path. Retain interval bounds for later concatenation. -/
@[expose] public section
namespace TriAPX.Patch.Single
variable (A : Single) (a : Assignment A.v) {t : ℕ} {x s : ℤ}

theorem onTurn (h : t ≤ A.P.q+1) (l : 0 ≤ x-A.rail.turnStart t+s)
    (r : x-A.rail.turnStart t+s ≤ (A.P.turnPath t).len) :
    0 ≤ x-A.serpStart+s ∧ x-A.serpStart+s ≤ (A.serpent a).len ∧
    (A.serpent a).atTime (x-A.serpStart+s) =
      (A.P.turnPath t).atTime (x-A.rail.turnStart t+s) := by
  let p := (A.weave a).build (A.P.q+1) (by omega)
  have b : t < A.P.q+2 := Nat.lt_succ_of_le h
  have e : x-A.serpStart+s = (A.weave a).clock t b+(x-A.rail.turnStart t+s) := by
    rw [← A.weaveClock a b]; ring
  rw [e]
  exact ⟨add_nonneg ((A.weave a).nonneg b) l,p.room b h r,p.trace t b h _ l r⟩

theorem onLeg (h : t ≤ A.P.q) (l : 0 ≤ x-A.rail.legTime t+s)
    (r : x-A.rail.legTime t+s ≤ (A.leg a t).len) :
    0 ≤ x-A.serpStart+s ∧ x-A.serpStart+s ≤ (A.serpent a).len ∧
    (A.serpent a).atTime (x-A.serpStart+s) =
      (A.leg a t).atTime (x-A.rail.legTime t+s) := by
  let p := (A.weave a).build (A.P.q+1) (by omega)
  have b : t+1 < A.P.q+2 := by omega
  have g : t+1 ≤ A.P.q+1 := Nat.succ_le_succ h
  have e : x-A.serpStart+s = (A.weave a).between t b+(x-A.rail.legTime t+s) := by
    rw [← A.weaveLeg a b]; ring
  rw [e]
  have n : 0 ≤ (A.weave a).between t b :=
    add_nonneg ((A.weave a).nonneg (by omega : t < A.P.q+2)) (A.P.turnPath t).nonneg
  have upper := p.room b g ((A.weave a).piece (t+1) b).nonneg
  rw [add_zero] at upper
  exact ⟨add_nonneg n l,((A.weave a).cutRoom b r).trans upper,
    (A.weave a).traceCut b l r (by omega) g⟩

theorem serpentMarker {f : Bool} {i : ℕ} (b : A.P.initial f ≤ i) (c : i < A.P.count f)
    (l : 0 ≤ s) (r : s ≤ Strip.steps (markLabel A.P.count f i)) :
    0 ≤ A.rail.tick f i-A.serpStart+s ∧
    A.rail.tick f i-A.serpStart+s ≤ (A.serpent a).len ∧
    (A.serpent a).atTime (A.rail.tick f i-A.serpStart+s) = A.P.markAt f false i s := by
  obtain ⟨u,v,p⟩ := A.rail.turnRead b c l r
  obtain ⟨q,d,e⟩ := A.onTurn a (A.P.cover f i b c).1 u v
  exact ⟨q,d,e.trans p⟩

end TriAPX.Patch.Single
