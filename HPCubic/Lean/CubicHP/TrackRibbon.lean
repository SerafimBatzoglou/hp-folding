module

public import CubicHP.TrackBridgeTime

/-! A slab certificate for elastic paths with two or three gaps.
The edge proof only needs adjacency and proper turns. We impose
the slab condition on the actual covering boxes separately. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Ribbon
open Weave Elastic

variable {e : Arc} {h i j : ℕ}

theorem arc_run (u : Adj e.p e.q) (v : e.proper) (fix : e.kind = .fixed → h = 0) :
    Weave.Run (e.draw h) (2*h+1) := by
  have f : e.a.shape = .dot → h = 0 := by
    apply fun x => fix ?_
    unfold Arc.a at x
    cases a : e.kind <;> simp [a,Turn.left] at x ⊢
  have g : e.b.shape = .dot → h = 0 := by
    apply fun x => fix ?_
    unfold Arc.b at x
    cases a : e.kind <;> simp [a,Turn.right] at x ⊢
  constructor
  · intro i hi j hj eq
    unfold Arc.draw at eq
    split_ifs at eq
    · exact Ray.unique f (by omega) (by omega) eq
    · exact False.elim (Arc.distinct u v (by omega) (by omega) eq)
    · exact False.elim (Arc.distinct u v (by omega) (by omega) eq.symm)
    have := Ray.unique g (by omega) (by omega) eq
    omega
  intro i hi
  unfold Arc.draw
  split_ifs
  · exact Ray.step f (by omega)
  · rw [show 2*h+1-(i+1) = h by omega,show i = h by omega]
    exact Arc.turn_step e u h
  · omega
  rw [show 2*h+1-i = 2*h+1-(i+1)+1 by omega]
  exact adj_symm (Ray.step g (by omega))

def startAt (k : ℕ) : Segment → Site
  | [] => Board.diag k
  | e::_ => e.p

def edgeOK (k : ℕ) (s : Segment) (e : Arc) : Bool :=
  decide (Adj e.p e.q) && e.proper && e.q = startAt k s &&
    e.boxes.all (fun b => 0 ≤ b.d && b.z ≤ 0 && 0 ≤ b.lo && b.hi < 2*(k:ℤ) &&
      (region s).all (Box.apart b))

def legal (k : ℕ) : Segment → Bool
  | [] => true
  | e::s => edgeOK k s e && legal k s

def paint (k : ℕ) : Trace → Line
  | [] => fun _ => Board.diag k
  | (e,h)::l => fun j =>
    if j < 2*h+1 then e.draw h j else paint k l (j-(2*h+1))

variable {l : Trace} {k : ℕ}

theorem first (k : ℕ) (l : Trace) : paint k l 0 = startAt k (shape l) := by
  cases l with
  | nil => rfl
  | cons z l => obtain ⟨e,h⟩ := z; simp [paint,Arc.beginAt,startAt]

theorem last (k : ℕ) (l : Trace) : paint k l (Elastic.width l) = Board.diag k := by
  induction l with
  | nil => rfl
  | cons z l ih => obtain ⟨e,h⟩ := z; simp [paint,Elastic.width,ih]

theorem tail (k : ℕ) (l : Trace) (e : Arc) (h : ℕ) (b : 2*h+1 ≤ j) :
    paint k ((e,h)::l) j = paint k l (j-(2*h+1)) := by
  simp only [paint,ite_eq_right b.not_gt]

theorem head (c : e.q = startAt k (shape l)) (b : i ≤ 2*h+1) :
    paint k ((e,h)::l) i = e.draw h i := by
  rcases b.eq_or_lt with rfl|u
  · rw [tail _ _ _ _ le_rfl,Nat.sub_self,first,e.endAt,c]
  simp only [paint,ite_eq_left u]

end CubicHP.Ratio.Slide.Ribbon
