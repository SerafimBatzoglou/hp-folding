module

public import FccHP.CutRoles

/-! Lookup of the opposite ordered pair from a single observed
opening. No hypothesis about the other endpoint of the gap. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

structure AcrossOpening (f : Fold w) (L : Alphabet q k M) (v : Site)
    (P : ℕ → f.Post L R T) (n h s : ℕ) (I A B C D E : Idx w) (i j t : ℤ) : Prop where
  sign : t = 1 ∨ t = -1
  base : f.Seat v P s (3*h+4) I i
  start : f.Seat v P (s+1) n A j
  near : f.Seat v P (s+1) n B (j+t)
  far : f.Seat v P (s+1) n C (j+2*t)
  one : f.Seat v P s (3*h+6) D (i+t)
  two : f.Seat v P s (3*h+6) E (i+2*t)
  probe : f.TurnProbe L (P (s+1)).tag.flip A B C D E

theorem Packet.opening (g : f.Packet L R T v n h P) (lt : s+1 < h)
    (o : L.Opening (fun z => (P z).tag) h s I A B C)
    (seen : f.Seat v P (s+1) (3*h+3) A j) :
    ∃ D E i t, f.AcrossOpening L v P n h s I A B C D E i j t := by
  have room := g.room
  have pair := o.turn
  obtain ⟨mid,link,r,U,V,W,top,ex,rfl,rfl,rfl⟩ := o
  obtain ⟨i,base⟩ := g.path.backward (s := s) (by omega) (by omega) seen link mid
  obtain ⟨t,sign,order⟩ := g.path.excursion g.entry top (by omega) ex seen
  obtain ⟨a,one,two,three⟩ := order _ le_rfl ex.range
  have eq := g.path.same seen one
  have range := ex.range
  have bound := base.bound
  unfold Small at bound
  have near : f.Seat v P (s+1) n (V (s+1)) (j+t) := by
    rw [show j+t = a by omega]
    exact two.enlarge (by omega)
  have far : f.Seat v P (s+1) n (W (s+1)) (j+2*t) := by
    rw [show j+2*t = a+t by omega]
    exact three.enlarge (by omega)
  have start := seen.enlarge (by omega : 3*h+3 ≤ n)
  obtain ⟨D,E,p,q',probe⟩ := g.path.probe (by omega) sign (base.enlarge (by omega))
    start near far (by unfold Small; omega) link pair
  exact ⟨D,E,i,t,sign,base,start,near,far,⟨by unfold Small; omega,p.site⟩,
    ⟨by unfold Small; omega,q'.site⟩,probe⟩

end FccHP.Fold
