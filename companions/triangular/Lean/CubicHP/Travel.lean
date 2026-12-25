module

public import CubicHP.Corridor

/-! A clean middle has both neighboring levels on its own strand.
    Read the gate on the selected side as an actual directed transit. -/
@[expose] public section
namespace CubicHP.Spell
variable {g m d b q : ℕ} {ss : List Strand} {s : Strand}
  {f : Fold (word g m ss)} {i j : Idx (word g m ss)}

theorem Occurs.interior (a : Occurs i d s b) (c : f.Ready 1 (f.pos i)) :
    0 < b ∧ b < s.gates.length := by
  obtain ⟨pre,post,l,r,h,_,rfl⟩ := a
  have idx := h.index
  constructor
  · by_contra bad
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e,show span [] = 0 by rfl] at idx
    obtain ⟨j,eq,hj,notReg⟩ := end_left (g := g) (m := m) h.strand
    exact notReg (c.joins _ hj (f.distance (by omega) (by omega)))
  · rw [h.gates,List.length_append]
    by_contra bad
    have e : r = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨j,eq,hj,notReg⟩ := end_right (g := g) (m := m) h.strand
    rw [h.gates,e,List.append_nil] at eq
    exact notReg (c.joins _ hj (f.distance (by omega) (by omega)))

def gateIndex (rev : Bool) (b : ℕ) := if rev then b-1 else b
def ahead (rev : Bool) (b : ℕ) := if rev then b-1 else b+1

def facing {w : Word} (f : Fold w) (i : Idx w) (rev : Bool) :=
  if rev then -axisAt f i else axisAt f i

def port {w : Word} (f : Fold w) (i : Idx w) (rev : Bool) :=
  f.pos i + facing f i rev

theorem Occurs.travel (a : Occurs i d s b) (c : f.Ready 80 (f.pos i))
    (bound : ∀ k ∈ s.gates, k ≤ 4) (rev : Bool) :
    0 < b ∧ ∃ j q, Occurs j d s (ahead rev b) ∧
      s.gates[gateIndex rev b]? = some q ∧ f.Ready 53 (f.pos j) ∧
      Transit f (port f i rev) q (port f j (!rev)) := by
  obtain ⟨lo,hi⟩ := a.interior c.weaken
  have ix : gateIndex rev b < s.gates.length := by unfold gateIndex; split <;> omega
  have e := List.getElem?_eq_getElem ix
  obtain ⟨j,hj⟩ := occurs_at g m a.lookup.1 (i := ahead rev b)
    (by unfold ahead; split <;> omega)
  have near := a.near hj f bound (r := 1)
    (by unfold ahead; split <;> omega) (by unfold ahead; split <;> omega)
  have u : f.Ready 53 (f.pos j) := c.near near
  refine ⟨lo,j,_,hj,e,u,?_⟩
  cases rev with
  | false =>
    have t := a.transit hj rfl e u
    exact t
  | true =>
    have t := hj.transit a (by change b = b-1+1; omega) e c.weaken
    exact t.reverse

end CubicHP.Spell
