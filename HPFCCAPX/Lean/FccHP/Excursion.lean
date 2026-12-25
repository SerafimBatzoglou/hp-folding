module

public import FccHP.Separation

/-! Follow all three passes in word order from the initial middle.
The two turns cost one axial site each, even at time zero. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

structure ThreePasses (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (l r m : ℕ) (A B C : ℕ → Idx w) : Prop where
  one : f.Located v P l r m A
  two : f.Located v P l r m B
  three : f.Located v P l r m C
  closing : ∃ i j, f.Seat v P r m (A r) i ∧ f.Seat v P r m (B r) j ∧ (j = i+1 ∨ j = i-1)
  opening : ∃ i j, f.Seat v P l m (B l) i ∧ f.Seat v P l m (C l) j ∧ (j = i+1 ∨ j = i-1)

theorem Channel.lift_three (g : f.Channel L R T v n h P) (entry : f.Entry L R T v n P)
    (top : r < h) (room : b+3*(r-l)+2 ≤ n)
    (ex : L.Excursion (fun z => (P z).tag) l r A B C) (init : f.Seat v P l b (A l) i) :
    f.ThreePasses v P l r (b+3*(r-l)+2) A B C := by
  have range := ex.range
  have one := g.locate_forward top.le (by omega) ex.first init
  obtain ⟨_,aEnd⟩ := one _ range le_rfl
  obtain ⟨_,closing,bEnd⟩ := g.close_turn top (by omega) aEnd ex.close
    (ex.second.mid _ range le_rfl)
  have two := g.locate_backward top.le (by omega) ex.second bEnd
  obtain ⟨_,bStart⟩ := two _ le_rfl range
  obtain ⟨_,opening,cStart⟩ := g.open_turn entry (by omega) (by omega) bStart ex.start
    (ex.third.mid _ le_rfl range)
  have three := g.locate_forward top.le (by omega) ex.third cStart
  exact ⟨one.enlarge (by omega),two.enlarge (by omega),three.enlarge (by omega),
    ⟨_,_,aEnd.enlarge (by omega),bEnd.enlarge (by omega),closing⟩,
    ⟨_,_,bStart.enlarge (by omega),cStart.enlarge (by omega),opening⟩⟩

end FccHP.Fold
