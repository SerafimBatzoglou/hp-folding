module

public import FccHP.Strand

/-! One observed visit determines a full block within two axial
sites. Recovery may travel much farther inside the clean margin. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}
  {U V W : ℕ → Idx w → Prop}

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem solid_one (seat : f.Seat v P s b x i) (one : ∀ y, U s y ↔ y = x) :
    f.Solid v P U s (b+2) := by
  refine ⟨?_,i,0,by omega,?_⟩
  · intro y mem
    rw [(one y).mp mem]
    exact ⟨_,seat.enlarge (by omega)⟩
  intro j
  constructor
  · rintro ⟨y,mem,pos⟩
    rw [(one y).mp mem] at pos
    have := onRow.injective g.axis.direction (pos.symm.trans seat.site)
    unfold Small
    omega
  · intro eq
    unfold Small at eq
    rw [show j = i by omega]
    exact ⟨_,(one x).mpr rfl,seat.site⟩

theorem solid_three {d : ℤ} (sign : d = 1 ∨ d = -1)
    (left : f.Seat v P s m (A s) (j-d)) (middle : f.Seat v P s m (B s) j)
    (right : f.Seat v P s m (C s) (j+d))
    (three : ∀ y, U s y ↔ y = A s ∨ y = B s ∨ y = C s)
    (hit : f.Hits v P U s b) : f.Solid v P U s (b+2) := by
  have shape (a : ℤ) : f.Occupies v P U s a ↔ Small 1 (a-j) := by
    constructor
    · rintro ⟨y,mem,pos⟩
      rcases (three y).mp mem with rfl|rfl|rfl
      · have := onRow.injective g.axis.direction (pos.symm.trans left.site)
        unfold Small; omega
      · have := onRow.injective g.axis.direction (pos.symm.trans middle.site)
        unfold Small; omega
      · have := onRow.injective g.axis.direction (pos.symm.trans right.site)
        unfold Small; omega
    · intro near
      unfold Small at near
      rcases (show a = j-d ∨ a = j ∨ a = j+d by omega) with e|e|e
      · rw [e]; exact ⟨_,(three _).mpr (.inl rfl),left.site⟩
      · rw [e]; exact ⟨_,(three _).mpr (.inr (.inl rfl)),middle.site⟩
      · rw [e]; exact ⟨_,(three _).mpr (.inr (.inr rfl)),right.site⟩
  refine ⟨?_,j,1,le_rfl,shape⟩
  obtain ⟨i,bound,mem⟩ := hit
  have near := (shape i).mp mem
  unfold Small at bound near
  intro y ys
  rcases (three y).mp ys with rfl|rfl|rfl
  · exact ⟨_,by unfold Small; omega,left.site⟩
  · exact ⟨_,by unfold Small; omega,middle.site⟩
  · exact ⟨_,by unfold Small; omega,right.site⟩

theorem solid (entry : f.Entry L R T v n P)
    (strand : L.Strand (fun z => (P z).tag) h U) (lt : s < h)
    (room : b+6*h+4 ≤ n) (hit : f.Hits v P U s b) :
    f.Solid v P U s (b+2) := by
  obtain ⟨i,bound,x,mem,pos⟩ := hit
  have seat : f.Seat v P s b x i := ⟨bound,pos⟩
  rcases strand.row s lt with ⟨y,_,one⟩|⟨l,r,A,B,C,top,ex,lo,hi,three⟩
  · have := (one x).mp mem
    subst y
    exact g.solid_one seat one
  · obtain ⟨d,sign,order⟩ := g.recover_block entry top (by omega) ex lo hi seat ((three x).mp mem)
    obtain ⟨j,left,middle,right⟩ := order _ lo hi
    exact g.solid_three sign left middle right three (seat.hit mem)

end Channel
end FccHP.Fold
