module

public import CubicHP.Carry

/-! Accumulate the two physical readings without resetting a direction
    or an edge at intermediate gates. The short reverse index cannot
    underflow, because every step starts at an interior level. -/
@[expose] public section
namespace CubicHP
open Spell

def atLevel (rev : Bool) (b t : ℕ) := if rev then b-t else b+t

theorem atLevel_zero (rev : Bool) (b : ℕ) : atLevel rev b 0 = b := by
  cases rev <;> simp [atLevel]

theorem atLevel_succ (rev : Bool) (b t : ℕ) :
    atLevel rev b (t+1) = atLevel rev (ahead rev b) t := by
  cases rev <;> simp only [atLevel,ahead,Bool.false_eq_true,↓reduceIte] <;> omega

theorem rev_room {rev : Bool} {b d : ℕ} (lo : 0 < b)
    (h : rev = true → d ≤ ahead rev b) : rev = true → d+1 ≤ b := by
  rintro rfl
  have bound := h rfl
  change d ≤ b-1 at bound
  omega

namespace Graph
variable {g M w l d b c : ℕ} {G : Graph g} {name : Vertex → Name M w} {e : Fin g}
  {f : Fold (G.word name)} {j i k : Idx (G.word name)} {r s : Reader g}

def Follows (G : Graph g) (name : Vertex → Name M w) (e : Fin g)
    (l d : ℕ) (r : Reader g) (b : ℕ) (s : Reader g) (c : ℕ) :=
  (r.rev = true → d ≤ b) ∧ (s.rev = true → d ≤ c) ∧
    ∀ t < d, ∃ a q m, (G.plan name e)[l+t]? = some a ∧
      G.Reads name r (atLevel r.rev b t) q ∧ G.Reads name s (atLevel s.rev c t) m ∧
      SplitGate a q m

theorem Corridor.follow (walk : G.Corridor name f e l d j) (pos : 0 < w)
    (left : G.Ride name f j r b i) (right : G.Ride name f j s c k) (ne : i ≠ k) :
    G.Follows name e l d r b s c := by
  induction walk generalizing i k b c with
  | stop node => exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,fun t h => by omega⟩
  | @step l d u v a node gate go tail ih =>
    obtain ⟨lo,hi,x,y,q,m,left',right',diff,rq,sm,hit⟩ := node.carry pos go left right ne
    obtain ⟨h₁,h₂,rest⟩ := ih left' right' diff
    refine ⟨rev_room lo h₁,rev_room hi h₂,?_⟩
    intro t ht
    cases t with
    | zero =>
      rw [atLevel_zero,atLevel_zero]
      exact ⟨a,q,m,gate,rq,sm,hit⟩
    | succ t =>
      rw [atLevel_succ,atLevel_succ,show l+(t+1) = l+1+t by omega]
      exact rest t (by omega)

def window (G : Graph g) (name : Vertex → Name M w) (r : Reader g) (b : ℕ) : DataWindow M w :=
  ⟨r.side,G.leftName name r.side r.edge,G.rightName name r.side r.edge,
    if r.rev then b-K w else b,r.rev⟩

theorem Reads.window {q t : ℕ} (h : G.Reads name r (atLevel r.rev b t) q)
    (fit : r.rev = true → K w ≤ b) (lt : t < K w) : (G.window name r b).reads t q := by
  have eq : readSlot w (if r.rev then b-K w else b) r.rev t =
      gateIndex r.rev (atLevel r.rev b t) := by
    cases rev : r.rev <;> simp only [atLevel,gateIndex,readSlot,rev,Bool.false_eq_true,↓reduceIte] at *
    have := fit trivial
    omega
  change (G.source name r).gates[readSlot w (if r.rev then b-K w else b) r.rev t]? = _
  rw [eq]
  exact h

theorem Follows.compares {p : Fin M} (h : G.Follows name e (K w*p.val) (K w) r b s c) :
    Compares (G.acLeft name e) (G.acRight name e) p (G.window name r b) (G.window name s c) := by
  intro t lt
  obtain ⟨a,q,m,gate,rq,sm,split⟩ := h.2.2 t lt
  exact ⟨a,q,m,gate,rq.window h.1 lt,sm.window h.2.1 lt,split⟩

end Graph
end CubicHP
