module

public import SquareFold.DrawingChain

/-! Pull the local move hypotheses from the semantics of two
nonempty prefixes. This accounts for every possible split digit. -/
@[expose] public section
namespace SquareFold.Drawing
open Replay (Gaps span)

variable {x y : Gaps} {d e R v : ℤ} {M : ℤ → Prop} {f g t : ℕ}

theorem Chain.marked (a : Chain x d M) (ne : 0 < x.length) (ev : span x % 2 = 0) :
    Marked (Replay.ends x) d M := by
  have := a.minimum
  obtain ⟨u,p,w⟩ := a.sizes
  have len : 2 ≤ d := by omega
  have par : d%2 = 0 := by omega
  unfold Replay.ends
  split
  · have z : d=2 := by omega
    refine ⟨len,par,iff_of_true rfl z,a.first,a.last,Or.inl rfl,Or.inl rfl,?_⟩
    dsimp only
    split
    · refine Or.inr ⟨rfl,z,?_⟩
      apply a.front_mark
      cases a with
      | nil => simp at ne
      | step =>
        simp only [List.headD_cons,span,List.map_cons,List.sum_cons] at *
        omega
    exact Or.inl rfl
  have big : 4 ≤ d := by omega
  refine ⟨len,par,iff_of_false (by simp) (by omega),a.first,a.last,?_,?_,Or.inl rfl⟩
  · dsimp only
    split
    · exact Or.inr ⟨rfl,big,a.front_mark ‹_›⟩
    exact Or.inl rfl
  dsimp only
  split
  · exact Or.inr ⟨rfl,big,a.back_mark ne ‹_›⟩
  exact Or.inl rfl

theorem options (a : Chain x d M) (b : Chain y e (fun i => M (R-i)))
    (l : 0 < x.length) (r : 0 < y.length) (hf : valid f) (room : d+e < R)
    (opt : (g,v) ∈ Replay.options x y f t) : Produces f g d e R M v := by
  simp only [Replay.options] at opt
  split at opt
  · split at opt
    · rename_i h
      exact signed (a.marked l h.2.1) (b.marked r h.2.2) room h.1 opt
    simp at opt
  split at opt
  · split at opt
    · simp at opt
    rename_i h
    obtain ⟨p,q,eq,b₁,b₂⟩ := b.split t
    have hl := a.minimum
    have hu := b₁.minimum
    rw [List.length_take] at hu
    have req : Request (span x) (span (y.take t)) (span (y.drop t)) d p q R M :=
      ⟨a.sizes,b₁.sizes,b₂.sizes,by omega,by omega,by omega,by omega,by omega,
       a.first,by simpa using b.first,a.last,b₁.last,b₂.last⟩
    rw [eq]
    exact req.unsigned hf opt
  simp at opt

end SquareFold.Drawing
