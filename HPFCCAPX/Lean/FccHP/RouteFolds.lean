module

public import FccHP.RouteEnds
public import FccHP.WordBounds

/-! Each bridge contains the final and initial P of the
neighboring strands, in addition to the spacer letters. -/
@[expose] public section
namespace FccHP.Route
variable {k : ℕ} {i j : Fin k} {t : Fin k → Tip}
variable {B : ℤ} {p q : Fin k → Tip} {x : Site}
variable {L : ℕ} {u v : Site} {f : ℤ → Site} {A : Site → Prop}

theorem Valid.realize (h : Valid f u v L A) :
    ∃ F : Fold (spacer (L+1)),
      (∀ t, t.val = 0 → F.pos t = cart u) ∧
      (∀ t, t.val = L → F.pos t = cart v) ∧
      ∀ t, ∃ x, A x ∧ F.pos t = cart x := by
  have len (t : Idx (spacer (L+1))) : t.val ≤ L := by
    have := t.isLt
    have := spacer_length (L+1)
    omega
  let pos (t : Idx (spacer (L+1))) := cart (f t.val)
  have inj : Function.Injective pos := by
    intro s t eq
    have e := cart_inj eq
    rcases lt_trichotomy s.val t.val with l|l|l
    · exact (h.inj s.val t.val (by omega) (by omega) (by have := len t; omega) e).elim
    · exact Fin.ext l
    · exact (h.inj t.val s.val (by omega) (by omega) (by have := len s; omega) e.symm).elim
  have step (s t : Idx (spacer (L+1))) (e : s.val+1=t.val) : Adj (pos s) (pos t) := by
    have := len t
    have near := h.step s.val (by omega) (by omega)
    rw [show (s.val : ℤ)+1=t.val by omega] at near
    exact near
  refine ⟨⟨pos,fun _ => lattice _,inj,step⟩,?_,?_,?_⟩
  · intro t eq
    change cart (f t.val) = _
    rw [eq,Nat.cast_zero,h.start]
  · intro t eq
    change cart (f t.val) = _
    rw [eq,h.finish]
  · intro t
    exact ⟨f t.val,h.inside _ (by omega) (by have := len t; omega),rfl⟩

def size (bits P g : ℕ) : ℤ := (g + Alphabet.period bits*P*Alphabet.cap bits + 100 : ℕ)

theorem size_spacing (bits P g : ℕ) :
    (Seven.spacing bits P g : ℤ) = 100000*size bits P g := by
  unfold Seven.spacing size
  push_cast
  rfl

end FccHP.Route
