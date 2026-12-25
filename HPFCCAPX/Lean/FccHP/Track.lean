module

public import FccHP.Solid

/-! One hit on any section suffices to locate a strand in every
section. Propagating a hit by one row costs at most three sites. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

namespace Channel
variable (g : f.Channel L R T v n h P) (entry : f.Entry L R T v n P)
  (strand : L.Strand (fun z => (P z).tag) h U)
include g entry strand

theorem hit_forward (lt : s+1 < h) (room : b+6*h+4 ≤ n)
    (hit : f.Hits v P U s b) : f.Hits v P U (s+1) (b+3) := by
  obtain ⟨x,y,mx,my,step⟩ := strand.bridge s lt
  obtain ⟨_,u⟩ := (g.solid entry strand (by omega) room hit).covers x mx
  obtain ⟨_,t⟩ := g.forward (by omega) (by omega) u step (strand.center lt my)
  exact t.hit my

theorem hit_backward (lt : s+1 < h) (room : b+6*h+4 ≤ n)
    (hit : f.Hits v P U (s+1) b) : f.Hits v P U s (b+3) := by
  obtain ⟨x,y,mx,my,step⟩ := strand.bridge s lt
  obtain ⟨_,u⟩ := (g.solid entry strand lt room hit).covers y my
  obtain ⟨_,t⟩ := g.backward (s := s) (by omega) (by omega) u step
    (strand.center (by omega) mx)
  exact t.hit mx

theorem track (lt : s < h) (room : b+9*h+4 ≤ n) (hit : f.Hits v P U s b)
    (a : ℕ) (top : a < h) : f.Solid v P U a (b+3*h+2) := by
  apply g.solid entry strand top (by omega)
  by_cases le : s ≤ a
  · suffices f.Hits v P U a (b+3*(a-s)) from this.enlarge (by omega)
    induction a, le using Nat.le_induction with
    | base => exact hit.enlarge (by omega)
    | succ a low ih =>
      have prev := ih (by omega)
      exact (g.hit_forward entry strand top (by omega) prev).enlarge (by omega)
  · have walk (d a : ℕ) (time : d+a = s) : f.Hits v P U a (b+3*d) := by
      induction d generalizing a with
      | zero =>
        rw [show a = s by omega]
        exact hit.enlarge (by omega)
      | succ d ih =>
        have prev := ih (a+1) (by omega)
        exact (g.hit_backward entry strand (s := a) (by omega) (by omega) prev).enlarge (by omega)
    exact (walk (s-a) a (by omega)).enlarge (by omega)

end Channel
end FccHP.Fold
