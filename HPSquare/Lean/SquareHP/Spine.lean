module

public import SquareHP.Orientation

/-! The ordered visits exhaust all ten B arms. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program

theorem tight_steps {N : ℕ} (p : ℕ → ℕ) (upper : p N ≤ N)
    (step : ∀ t, t < N → p t < p (t+1)) (t : ℕ) (ht : t ≤ N) : p t = t := by
  have span (a d : ℕ) (h : a+d ≤ N) : p a + d ≤ p (a+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := ih (by omega)
      have := step (a+d) (by omega)
      rw [← Nat.add_assoc a d 1]
      omega
  have l := span 0 t (by omega)
  have r := span t (N-t) (by omega)
  rw [Nat.zero_add] at l
  rw [Nat.add_sub_of_le ht] at r
  omega

structure OrderedRun {w : Word} (g : Fold w) (a : HPos w → Fin 21)
    (c : g.graph.ConnectedComponent) where
  v : ℕ → HPos w
  seg : Segment g a c v
  rise : row (a (v 0)).val < row (a (v 2)).val

variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

abbrev Spine (c : f.graph.ConnectedComponent) := OrderedRun f B.arm c

theorem spine_exists {c : f.graph.ConnectedComponent} (h : c ∈ B.spanning f) :
    Nonempty (B.Spine f c) := by
  obtain ⟨C⟩ := B.strand_exists f h
  obtain ⟨_,seg⟩ := C.segment
  obtain ⟨z,hz,dir⟩ := seg.orient
  exact ⟨⟨z,hz,dir⟩⟩

namespace Spine
variable {B f} {c : f.graph.ConnectedComponent} (C : B.Spine f c)

theorem up (t : ℕ) (ht : t+2 ≤ 18) : B.lineNo (C.v t) < B.lineNo (C.v (t+2)) :=
  (C.seg.direction t ht).mp C.rise

theorem b_slot (t : ℕ) (ht : t ≤ 9) : (B.arm (C.v (2*t))).val = 20-t := by
  let p := fun k => 20 - (B.arm (C.v (2*k))).val
  have bound (k) (hk : k ≤ 9) : 11 ≤ (B.arm (C.v (2*k))).val :=
    (C.seg.color _ (by omega)).mpr (by omega)
  have step (k : ℕ) (hk : k < 9) : p k < p (k+1) := by
    have a := C.up (2*k) (by omega)
    rw [show 2*k+2 = 2*(k+1) by omega] at a
    have := bound k hk.le
    have := bound (k+1) hk
    have := (B.arm (C.v (2*k))).isLt
    unfold lineNo row at a
    unfold p
    split_ifs at a <;> omega
  have h := bound 9 le_rfl
  have e := tight_steps (N := 9) p (by unfold p; omega) step t ht
  have := (B.arm (C.v (2*t))).isLt
  unfold p at e
  omega

theorem b_row (t : ℕ) (ht : t ≤ 9) : B.lineNo (C.v (2*t)) = 2*t+1 := by
  rw [lineNo,C.b_slot t ht,row]
  split <;> omega

theorem a_slot (t : ℕ) (ht : t < 9) : (B.arm (C.v (2*t+1))).val < 11 := by
  have := C.seg.color (2*t+1) (by omega)
  omega

theorem separate {d : f.graph.ConnectedComponent} (D : B.Spine f d) (ne : c ≠ d)
    {t u : ℕ} (ht : t ≤ 18) (hu : u ≤ 18) : C.v t ≠ D.v u := by
  intro eq
  have h := C.seg.comp t ht
  rw [eq,D.seg.comp u hu] at h
  exact ne h.symm

end Spine
end SquareHP.Rails.Size.Program
