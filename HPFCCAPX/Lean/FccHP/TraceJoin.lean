module

public import FccHP.PassTrace

/-! Concatenate passes in chronological order. The two intervals
may lie in either order in the actual word. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M l r m o e u v i j s a b c d : ℕ} {L : Alphabet q k M}
  {tag : ℕ → Tag q} {A B C : ℕ → Idx w}

theorem Trace.join (p : L.Trace tag l m a b i u A) (q' : L.Trace tag m r c d v j B)
    (order : (a = o ∧ b = c ∧ d = e) ∨ (c = o ∧ d = a ∧ b = e))
    (step : u+1 = v ∨ v+1 = u) :
    ∃ T : ℕ → Idx w, L.Trace tag l r o e i j T := by
  have l₁ := p.rows
  have l₂ := q'.rows
  have w₁ := p.width
  have w₂ := q'.width
  let T := fun s => if s < m then A s else B s
  have left {z : ℕ} (lt : z < m) : T z = A z := ite_eq_left lt
  have right {z : ℕ} (le : m ≤ z) : T z = B z := ite_eq_right (by omega)
  have here (s : ℕ) (lo : l ≤ s) (hi : s < r) : L.rows tag w o e s (T s) := by
    by_cases lt : s < m
    · obtain ⟨x,y,mid,leg⟩ := p.atRow s lo lt
      rw [left lt]
      exact ⟨by omega,by omega,mid,leg⟩
    · obtain ⟨x,y,mid,leg⟩ := q'.atRow s (by omega) hi
      rw [right (by omega)]
      exact ⟨by omega,by omega,mid,leg⟩
  refine ⟨T,by omega,by omega,⟨fun s lo hi => (here s lo (by omega)).2.2.1,?_⟩,here,?_,
    by rw [left l₁]; exact p.first,by rw [right (by omega : m ≤ r-1)]; exact q'.last⟩
  · intro s lo hi
    rcases lt_trichotomy (s+1) m with x|x|x
    · rw [left (by omega : s < m),left x]
      exact p.pass.step _ lo (by omega)
    · rw [left (by omega : s < m),right x.ge,x]
      have edge := p.last.join q'.first step
      rwa [show m-1 = s by omega] at edge
    · rw [right (by omega : m ≤ s),right x.le]
      exact q'.pass.step _ (by omega) hi
  · intro z lo hi mid
    by_cases cut : a ≤ z.val ∧ z.val < b
    · obtain ⟨s,ls,sm,eq⟩ := p.cover z cut.1 cut.2 mid
      exact ⟨s,ls,by omega,by rw [left sm]; exact eq⟩
    · obtain ⟨s,ms,sr,eq⟩ := q'.cover z (by omega) (by omega) mid
      exact ⟨s,by omega,sr,by rw [right ms]; exact eq⟩

end FccHP.Alphabet
