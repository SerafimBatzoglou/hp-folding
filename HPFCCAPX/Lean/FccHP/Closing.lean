module

public import FccHP.Opening

/-! The donor's through cannot be the borrower's own through.
This determines the sign of the closing pair and the unique
through at the other end of the gap. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {x y X Y v d p z : Site} {a b : Tag q} {i j t : ℤ}
  {A B C D E I J : Idx w} {l r m : ℕ}
  {U V W : ℕ → Idx w} {P : ℕ → f.Post L R T} {s : ℕ}

namespace Packet
variable (g : f.Packet L R T v n h P)
include g

theorem closing {K : Idx w} (lt : s < h)
    (close : L.Closing (fun z => (P z).tag) s D E J K)
    (one : f.Seat v P s (3*h+6) D i) (two : f.Seat v P s (3*h+6) E j) :
    f.Seat v P s n J (2*j-i) := by
  obtain ⟨_,_,l,U,V,W,ex,rfl,rfl,rfl⟩ := close
  have room := g.room
  have lo := ex.range
  obtain ⟨_,_,order⟩ := g.path.recover_block g.entry lt (by omega) ex lo le_rfl one (.inl rfl)
  obtain ⟨a,left,center,right⟩ := order _ lo le_rfl
  have := g.path.same left one
  have := g.path.same center two
  have site := right.enlarge (m := n) (by omega)
  convert site using 1
  omega

theorem donor_side {K : Idx w} (lt : s < h)
    (u : f.AcrossOpening L v P n h s I A B C D E i j t)
    (diff : J ≠ I)
    (roles : L.Closing (fun z => (P z).tag) s D E J K ∨
      L.Closing (fun z => (P z).tag) s E D J K) :
    L.Closing (fun z => (P z).tag) s D E J K ∧ f.Seat v P s n J (i+3*t) := by
  rcases roles with c|c
  · have y := g.closing lt c u.one u.two
    rw [show 2*(i+2*t)-(i+t) = i+3*t by omega] at y
    exact ⟨c,y⟩
  · have y := g.closing lt c u.two u.one
    have ne := y.ne u.base diff
    omega

end Packet
end FccHP.Fold
