module

public import CubicHP.IntervalBlocks

/-! The fixed compressed line expands to a contiguous part of the
true interval word. Arbitrary initial and final intervals are allowed. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval
noncomputable section
open Circle Run

def first (w : Word) (i : Bool) (k : ℕ) := if i then lo w k else lo w k+1
def last (w : Word) (i : Bool) (k : ℕ) := if i then hi w k-1 else hi w k

variable {w : Word} {k : ℕ}

theorem piece (p : Shape w k) (i : Bool) :
    first w i k ≤ last w i k ∧ last w i k < size w ∧ site w i (last w i k) ∧
    Unpack (Run.letters w i false k) (span w i (first w i k) (last w i k)) := by
  have := p.last
  have := p.first
  have := p.bound
  cases i
  · exact ⟨by simp [first,last]; omega,p.bound,p.after,front_span p⟩
  exact ⟨by simp [first,last]; omega,by simp [last]; omega,
    p.odd (hi w k-1) (by omega) (by omega),rear_span p⟩

theorem segment (i : Bool) (ks : List ℕ) (m : ∀ t ∈ k::ks, Shape w t)
    (c : (k::ks).IsChain (Adjacent w)) :
    ∃ b, first w i k ≤ b ∧ b < size w ∧ site w i b ∧
      Unpack ((k::ks).flatMap (Run.letters w i false)) (span w i (first w i k) b) := by
  induction ks generalizing k with
  | nil =>
    obtain ⟨l,r,f,e⟩ := piece (m k List.mem_cons_self) i
    exact ⟨_,l,r,f,by simpa using e⟩
  | cons j js ih =>
    have p := m k List.mem_cons_self
    obtain ⟨d,_,_,g⟩ := piece p i
    obtain ⟨b,l,r,f,e⟩ := ih (k := j) (fun t a => m t (List.mem_cons_of_mem _ a)) c.tail
    have t := touching p (m j (by simp)) (List.isChain_cons_cons.mp c).1
    have a : last w i k = first w i j := by cases i <;> simp [first,last,t]
    rw [a] at d g
    refine ⟨b,d.trans l,r,f,?_⟩
    rw [List.flatMap_cons,span_add w i d l]
    exact g.append e

def Inside (s t : Stream) := ∃ u a v, t = u ++ a ++ v ∧ Unpack s a

theorem Inside.turn {s t : Stream} (h : Inside s t) : Inside (Interval.turn s) (Interval.turn t) := by
  obtain ⟨u,a,v,rfl,e⟩ := h
  exact ⟨_,_,_,by rw [turn_append,turn_append,← List.append_assoc],e.turn⟩

theorem forwards (w : Word) (i : Bool) : Inside (lines w i false) (row w i false) := by
  have c := inner_chain w
  have m : ∀ k ∈ sorted (interior w), Shape w k := fun _ h => shape (mem_sorted.mp h)
  change Inside ((sorted (interior w)).flatMap (Run.letters w i false)) _
  cases e : sorted (interior w) with
  | nil => exact ⟨[],[],_,rfl,.nil⟩
  | cons k ks =>
    rw [e] at m c
    obtain ⟨b,l,r,f,a⟩ := segment i ks m c
    obtain ⟨u,v,t⟩ := embedded l r f
    exact ⟨u,_,v,t,a⟩

theorem reverse_letters (w : Word) (i : Bool) (k : ℕ) :
    Run.letters w i true k = turn (Run.letters w i false k) := by
  cases i <;> simp [Run.letters,Cell.line,view,Cell.raw,chunk,turn,List.map_reverse]

theorem reverse_line (w : Word) (i : Bool) : lines w i true = turn (lines w i false) := by
  simp only [lines,order,turn,Bool.false_eq_true,↓reduceIte,List.reverse_flatMap,List.map_flatMap]
  exact congrArg (fun f => (sorted (interior w)).reverse.flatMap f)
    (funext (reverse_letters w i))

theorem physical (w : Word) (i j : Bool) : Inside (lines w i j) (row w i j) := by
  cases j
  · exact forwards w i
  rw [reverse_line]
  exact (forwards w i).turn

end
end CubicHP.Ratio.Frontier.Interval
