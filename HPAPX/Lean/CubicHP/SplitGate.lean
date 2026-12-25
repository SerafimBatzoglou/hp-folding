module

public import CubicHP.PivotSeat

/-! Compare the two ordered transits through a single gate. An exchange
    leaves the other data path in place. It cannot be the reflection. -/
@[expose] public section
namespace CubicHP
open Spell

def SplitGate (a : Gate) (q r : ℕ) :=
  nominal q = a.width ∧ nominal r = a.width ∧ firesAt q + firesAt r = a.hit.toNat

def Landings (x n : Site) (k : ℕ) (y z : Site) :=
  ∃ t v, Across n t ∧ Across n v ∧ t ≠ v ∧
    y = acrossGate x n k + t ∧ z = acrossGate x n k + v

variable {g m q r : ℕ} {ss : List Strand} {f : Fold (word g m ss)}
  {x y z n t v a b : Site} {gate : Gate}

theorem SplitGate.symm (h : SplitGate gate q r) : SplitGate gate r q :=
  ⟨h.2.1,h.1,by rw [Nat.add_comm]; exact h.2.2⟩

theorem Landings.symm {k : ℕ} (h : Landings x n k y z) : Landings x n k z y := by
  obtain ⟨u,w,h₁,h₂,ne,e,d⟩ := h
  exact ⟨w,u,h₂,h₁,ne.symm,d,e⟩

theorem Spell.Exchange.split (h : Exchange f x n a b)
    (first : Transit f (x+a) q y) (other : Transit f (x+v) r z)
    (tr : Across n v) (ne : v ≠ a) (nr : r ≠ 1) :
    SplitGate trigger q r ∧ Landings x n 2 y z := by
  have diff : v ≠ b := by
    rintro rfl
    exact nr (other.unique h.left.reverse).1
  obtain ⟨rfl,eq⟩ := first.unique h.pivot.route
  obtain ⟨rfl,eq'⟩ := other.unique (h.rest v tr ne diff)
  exact ⟨by unfold SplitGate; decide,b,v,h.pivot.last,tr,diff.symm,eq,eq'⟩

theorem Spell.Quiet.split (h : Quiet f x n gate.width) (off : gate.hit = false)
    (plain : gate.width ≠ 4) (first : Transit f (x+t) q y) (other : Transit f (x+v) r z)
    (ht : Across n t) (hv : Across n v) (ne : t ≠ v) :
    SplitGate gate q r ∧ Landings x n gate.width y z := by
  obtain ⟨rfl,eq⟩ := first.unique (h.2 _ ht)
  obtain ⟨rfl,eq'⟩ := other.unique (h.2 _ hv)
  exact ⟨by simp [SplitGate,nominal,firesAt,off,plain],t,v,ht,hv,ne,eq,eq'⟩

namespace Graph
variable {g M w l : ℕ} {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {f : Fold (G.word name)} {j u i k : Idx (G.word name)} {d d' : Bool}

theorem Station.split (node : G.Station name f e l j) (pos : 0 < w)
    (go : Row.Advance f j u gate)
    (dx : G.IsData name i) (dy : G.IsData name k) (rx : Seat f j i d t)
    (ry : Seat f j k d' v) (ne : i ≠ k)
    (first : Transit f (port f i d) q y) (other : Transit f (port f k d') r z)
    (nq : q ≠ 1) (nr : r ≠ 1) :
    SplitGate gate q r ∧ Landings (inTip f j) (-axisAt f j) gate.width y z := by
  rw [rx.port_eq] at first
  rw [ry.port_eq] at other
  have diff := (rx.distinct ry).mp ne
  rcases go.action with ⟨off,quiet⟩|⟨rfl,a,b,h⟩
  · have plain : gate.width ≠ 4 := by
      rcases go.lanes.pattern with ⟨h,_⟩|⟨h,_⟩ <;> omega
    exact quiet.split off plain first other rx.side ry.side diff
  · rcases node.pivot pos dx dy rx ry ne h.pivot with rfl|rfl
    · exact h.split first other ry.side diff.symm nr
    · obtain ⟨s,m⟩ := h.split other first rx.side diff nq
      exact ⟨s.symm,m.symm⟩

end Graph
end CubicHP
