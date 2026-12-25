module

public import FccHP.Touching

/-! The center packet and every neighbor it ever touches can be
tracked throughout the same finite channel. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

structure Packet (f : Fold w) (L : Alphabet q k M) (R T : ℕ)
    (v : Site) (n h : ℕ) (P : ℕ → f.Post L R T) : Prop where
  path : f.Channel L R T v n h P
  entry : f.Entry L R T v n P
  room : 12*h+7 ≤ n

def Visible (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (h : ℕ) (U : ℕ → Idx w → Prop) :=
  ∃ s, s < h ∧ f.Hits v P U s (3*h+3)

theorem Visible.origin (pos : 0 < h) (start : U 0 (P 0).i) : f.Visible v P h U :=
  ⟨0,pos,0,by unfold Small; omega,_,start,by rw [onRow,zero_zsmul,add_zero]⟩

theorem Solid.bound (u : f.Solid v P U s b) (axis : v ∈ dirs)
    (here : f.Occupies v P U s i) : Small b i := by
  obtain ⟨x,mem,site⟩ := here
  obtain ⟨j,t⟩ := u.covers _ mem
  rw [onRow.injective axis (site.symm.trans t.site)]
  exact t.bound

namespace Packet
variable (g : f.Packet L R T v n h P) (u : L.Strand (fun z => (P z).tag) h U)
include g u

theorem neighbor (start : U 0 (P 0).i) (lt : s < h)
    (touch : f.Touch v P U V s ∨ f.Touch v P V U s) : f.Visible v P h V := by
  have room := g.room
  have hit : f.Hits v P U 0 0 :=
    ⟨0,by unfold Small; omega,_,start,by rw [onRow,zero_zsmul,add_zero]⟩
  have row := g.path.track g.entry u (by omega) (by omega) hit _ lt
  refine ⟨s,lt,?_⟩
  rcases touch with ⟨i,x,y⟩|⟨i,y,x⟩
  · have := row.bound g.path.axis.direction x
    unfold Small at this
    exact ⟨i+1,by unfold Small; omega,y⟩
  · have := row.bound g.path.axis.direction x
    unfold Small at this
    exact ⟨i,by unfold Small; omega,y⟩

theorem tracks (seen : f.Visible v P h U) : f.Tracked v P h n U := by
  obtain ⟨s,lt,hit⟩ := seen
  exact g.path.tracked g.entry u lt (by have := g.room; omega) hit

theorem reference (seen : f.Visible v P h U) (mem : U 0 x) :
    f.pos x ∈ box (6*h+5) (f.pos (P 0).i) := by
  obtain ⟨s,lt,hit⟩ := seen
  have row := g.path.track g.entry u lt (by have := g.room; omega) hit 0 (by omega)
  obtain ⟨i,seat⟩ := row.covers _ mem
  rw [seat.site]
  exact zalong g.path.axis.direction _ (seat.enlarge (by omega : 3*h+3+3*h+2 ≤ 6*h+5)).bound

end Packet
end FccHP.Fold
