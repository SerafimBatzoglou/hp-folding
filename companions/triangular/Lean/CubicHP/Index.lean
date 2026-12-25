module

public import CubicHP.Ray
public import CubicHP.Gates

/-! A real walk has a signed unit-step trace. The two finite rays
    exchange roles on reflection, with both translated by the same
    transverse step. -/
@[expose] public section
namespace CubicHP

theorem Gate.Trace.flip {k q : ℕ} {x z : ℤ} {l : List ℤ} (p : Gate.Trace k x q l z) :
    Gate.Trace k (k+1-x) q (l.map (fun y => (k : ℤ)+1-y)) (k+1-z) := by
  induction p with
  | stop endpt => exact .stop (by omega)
  | step inner move _ ih =>
    exact .step (by omega) (by unfold Gate.Step at move ⊢; omega) ih

namespace Fold
variable {w : Word} {f : Fold w} {x n z u : Site} {d a b : ℕ}

def Exits (k : ℕ) (last : ℤ) (n u : Site) :=
  (last = 0 ∧ u = -n) ∨ (last = (k : ℤ)+1 ∧ u = n)

theorem Motion.indices (p : f.Motion x n d z u) (s : Syntax w)
    (cl : f.Clean (10*d+6) x) (left : f.Ray (d+1) x n a)
    (right : f.Ray (d+1) (hop x n) (-n) b) :
    ∃ l last, Gate.Trace (a+b) ((a : ℤ)+1) d l last ∧ Exits (a+b) last n u := by
  induction p generalizing a b with
  | @arrive x n h =>
    obtain rfl := right.triple_width h
    rw [Nat.add_zero]
    exact ⟨[],_,.stop (.inr rfl),.inr ⟨rfl,rfl⟩⟩
  | @pass x n d z u layer _ _ ih =>
    obtain ⟨j,rfl,rem⟩ := right.double_width layer
    rw [deeper,neg_neg] at rem
    have hn : n ∈ dirs := by simpa using dir_neg layer.1.unit
    have e := box_add (hop_step (x := x) hn) (adj_box (adj_add hn (hop x n)))
    have c : f.Clean (10*d+6) (hop x n+n) :=
      fun y hy => cl y (box_mono (box_add e hy) (by omega))
    obtain ⟨l,v,trace,ends⟩ := ih c (left.push layer) rem
    rw [show a + (j+1) = a+1+j by omega]
    exact ⟨_,v,.step (by omega) (.inl (by omega)) trace,ends⟩
  | @turn x n t d z u layer side _ _ ih =>
    have hn : n ∈ dirs := by simpa using dir_neg layer.1.unit
    have e := hop_step (x := x) hn
    have h := box_add e (adj_box (adj_add side.unit (hop x n)))
    have c : f.Clean (10*d+6) (hop x n+t) :=
      fun y hy => cl y (box_mono (box_add h hy) (by omega))
    have fwd := right.shorten.shift s side.neg
      (fun y hy => cl y (box_mono (box_add e hy) (by omega)))
    have back : f.Ray (d+1) (hop (hop x n+t) (-n)) (- -n) a := by
      rw [hop_slide,hop_back,neg_neg]
      exact left.shorten.shift s side cl.weaken
    obtain ⟨l,v,trace,ends⟩ := ih c fwd back
    rw [Nat.add_comm b a] at trace ends
    obtain ⟨j,eq,_⟩ := right.double_width layer
    refine ⟨_,_,.step (by omega) (.inr (by omega)) trace.flip,?_⟩
    rcases ends with ⟨last,rfl⟩|⟨last,rfl⟩
    · exact .inr ⟨by omega,neg_neg _⟩
    · exact .inl ⟨by omega,rfl⟩

theorem Motion.read (p : f.Motion x n d z u) (s : Syntax w) (cl : f.Clean (10*d+6) x)
    (start : f.Three x n) (ray : f.Ray (d+1) (hop x n) (-n) b) :
    ∃ l last, Gate.Read b d l last ∧ Exits b last n u := by
  obtain ⟨l,v,h,e⟩ := p.indices s cl (.triple start) ray
  rw [Nat.zero_add] at h e
  exact ⟨l,v,h,e⟩

/-- Starting at a triple, every ordinary word passage has a physical
    width observation and a valid slab trace, including its exit sign. -/
theorem read_of_word {i j : Idx w} (s : Syntax w) (reading : Reading i d j)
    (start : f.Three (f.pos i) n) (ready : f.Ready (10*d+10) (f.pos i)) :
    ∃ k u l last, k ≤ d+1 ∧ f.Ray (d+1) (hop (f.pos i) n) (-n) k ∧
      f.Motion (f.pos i) n d (f.pos j) u ∧ Gate.Read k d l last ∧ Exits k last n u := by
  obtain ⟨u,p⟩ := Motion.of_reading s reading start.1 ready.weaken
  have a := start.1.next s ready.weaken
  obtain ⟨k,le,h⟩ := a.ray s (ready.near (b := 5*(d+1)) (hop_step start.1.unit))
  obtain ⟨l,v,b,e⟩ := p.read s ready.clean.weaken start h
  exact ⟨k,u,l,v,le,h,p,b,e⟩

end Fold
end CubicHP
