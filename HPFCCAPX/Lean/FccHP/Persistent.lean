module

public import FccHP.Before

/-! Disjoint strands preserve block order on the entire packet.
No restriction is made on the number of other strands. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

namespace Channel
variable (g : f.Channel L R T v n h P)
  (u : f.Tracked v P h n U) (t : f.Tracked v P h n V) (diff : Apart h U V)
include g u t diff

theorem before_step (lt : s+1 < h) :
    f.Before v P U V s ↔ f.Before v P U V (s+1) := by
  obtain ⟨x,x',i,i',mx,mx',p,p',one⟩ := u.crossing lt
  obtain ⟨y,y',j,j',my,my',q',q'',two⟩ := t.crossing lt
  have delta := g.step_delta (by omega) p q' p' q'' one two
  have low : s < h := by omega
  have left : f.Occupies v P U s i := ⟨_,mx,p.site⟩
  have right : f.Occupies v P V s j := ⟨_,my,q'.site⟩
  have left' : f.Occupies v P U (s+1) i' := ⟨_,mx',p'.site⟩
  have right' : f.Occupies v P V (s+1) j' := ⟨_,my',q''.site⟩
  constructor
  · intro before
    have := before _ _ left right
    exact (u.rows _ lt).before (t.rows _ lt) (diff _ lt) left' right' (by omega)
  · intro before
    have := before _ _ left' right'
    exact (u.rows _ low).before (t.rows _ low) (diff _ low) left right (by omega)

theorem before_zero (lt : s < h) : f.Before v P U V s ↔ f.Before v P U V 0 := by
  induction s with
  | zero => rfl
  | succ s ih => exact (g.before_step u t diff lt).symm.trans (ih (by omega))

theorem persists (lt : s < h) (top : a < h) (order : f.Before v P U V s) :
    f.Before v P U V a :=
  (g.before_zero u t diff top).mpr ((g.before_zero u t diff lt).mp order)

end Channel
end FccHP.Fold
