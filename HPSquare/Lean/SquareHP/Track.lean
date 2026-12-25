module

public import SquareHP.Five

/-! Recover the actual five sites above a retained middle rank. The
    middle site and its two neighbors are full. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

structure Track {w : Word} (g : Fold w) (rowOf : HPos w → ℕ)
    (l : ℕ) (x : HPos w) (v : ℕ → HPos w) : Prop where
  mid : v (l+2) = x
  line : ∀ t, l ≤ t → t ≤ l+4 → rowOf (v t) = t
  step : ∀ t, l ≤ t → t < l+4 → g.graph.Adj (v t) (v (t+1))

variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  {l : ℕ} {x : HPos B.schedule.tape.word}

theorem track_exists (hx : x ∈ B.centers f l) : ∃ v, Track f B.lineNo l x v := by
  obtain ⟨rx,⟨y,z,ry,rz,p,q⟩,⟨u,w,ru,rw',a,b⟩⟩ := (B.mem_centers f).mp hx
  let v := fun t => if t = l then z else if t = l+1 then y else
    if t = l+2 then x else if t = l+3 then u else w
  have h0 : v l = z := by simp [v]
  have h1 : v (l+1) = y := by simp [v]
  have h2 : v (l+2) = x := by simp [v]
  have h3 : v (l+3) = u := by simp [v]
  have h4 : v (l+4) = w := by simp [v]
  refine ⟨v,h2,?_,?_⟩
  · intro t lo hi
    rcases (show t = l ∨ t = l+1 ∨ t = l+2 ∨ t = l+3 ∨ t = l+4 by omega) with
      e|e|e|e|e
    · rw [e,h0,rz]
    · rw [e,h1,ry]
    · rw [e,h2,rx]
    · rw [e,h3,ru]
    · rw [e,h4,rw']
  · intro t lo hi
    rcases (show t = l ∨ t = l+1 ∨ t = l+2 ∨ t = l+3 by omega) with e|e|e|e
    · rw [e,h0,h1]; exact q.symm
    · rw [e,h1,show l+1+1 = l+2 from rfl,h2]; exact p.symm
    · rw [e,h2,show l+2+1 = l+3 from rfl,h3]; exact a
    · rw [e,h3,show l+3+1 = l+4 from rfl,h4]; exact b

noncomputable def pickTrack (l : ℕ) (x : HPos B.schedule.tape.word) : ℕ → HPos B.schedule.tape.word :=
  if h : x ∈ B.centers f l then (B.track_exists f h).choose else fun _ => x

theorem picked (hx : x ∈ B.centers f l) : Track f B.lineNo l x (B.pickTrack f l x) := by
  rw [pickTrack,dite_eq_left hx]
  exact (B.track_exists f hx).choose_spec

namespace Track
variable {B f} {v : ℕ → HPos B.schedule.tape.word} (h : Track f B.lineNo l x v)
include h

theorem center : B.lineNo x = l+2 := h.mid ▸ h.line (l+2) (by omega) (by omega)

theorem component (t : ℕ) (lo : l ≤ t) (hi : t ≤ l+4) :
    f.graph.connectedComponentMk (v t) = f.graph.connectedComponentMk x := by
  have eq (r : ℕ) (a : l ≤ r) (b : r ≤ l+4) :
      f.graph.connectedComponentMk (v l) = f.graph.connectedComponentMk (v r) := by
    induction r, a using Nat.le_induction with
    | base => rfl
    | succ r hr ih => exact (ih (by omega)).trans (B.adj_comp f (h.step r hr b))
  rw [← h.mid]
  exact (eq t lo hi).symm.trans (eq _ (by omega) (by omega))

theorem full (t : ℕ) (lo : l ≤ t) (hi : t ≤ l+2) : f.Full (v (t+1)) := by
  have ne : (v t).val ≠ (v (t+2)).val := by
    intro eq
    have a := congrArg B.lineNo (show v t = v (t+2) from Subtype.ext eq)
    rw [h.line t lo (by omega),h.line (t+2) (by omega) (by omega)] at a
    omega
  have two : 1 < (f.mates (v (t+1)).val).card := Finset.one_lt_card.mpr
    ⟨(v t).val,(h.step t lo (by omega)).symm,(v (t+2)).val,h.step (t+1) (by omega) (by omega),ne⟩
  have := f.degree_le B.schedule.tape.capped (v (t+1)).property
  unfold Fold.Full
  omega

theorem mid_full : f.Full x := h.mid ▸ h.full (l+1) (by omega) (by omega)

end Track
end SquareHP.Rails.Size.Program
