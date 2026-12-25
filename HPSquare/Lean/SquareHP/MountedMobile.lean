module

public import SquareHP.MountedRail

/-! Translate the complete mobile construction and simultaneously
    place the three five-row programs on their physical axes. -/
@[expose] public section
namespace SquareHP.Draw

theorem Spelled.translate {c E a b x y z S}
    (v : Spelled c E a b (eastPort x y) (eastPort z y) S) (X Y : ℤ) :
    Spelled c E a b (eastPort (X+x) (Y+y)) (eastPort (X+z) (Y+y))
      (imageRegions (eastbound X (Y+2)) S) := by
  obtain ⟨o,t,h,p,k⟩ := v
  refine ⟨o,_,h.toEast X (Y+2),?_,?_⟩
  · intro r i
    simp only [imageTable,Function.comp_apply,(p r i).1,(p r i).2,eastbound,eastPort,
      Prod.mk.injEq]
    exact ⟨⟨trivial,by omega⟩,trivial,by omega⟩
  intro j l u w r i
  have := unit_cases (k j l u w r i)
  apply neighbor
  dsimp only [imageTable,Function.comp_apply,eastbound]
  omega

end SquareHP.Draw
namespace SquareHP.Rails.Instance
open Draw
variable {A : Instance}

theorem MountedCore.separate {l k E F S T} (a : A.MountedCore l E S)
    (b : A.MountedCore k F T) (ne : l ≠ k) : Apart S T := by
  intro r i t j p v w
  exact ne ((a.room _ i _ v).2.2.2.symm.trans (b.room _ j _ w).2.2.2)

namespace Assignment
variable (P : A.Assignment)

theorem mounted_mobile : ∃ S, A.MountedCore 10 P.sacrificed S := by
  obtain ⟨U,v⟩ := P.mobile
  have k := v.read.translate (1200*A.s.unitZ) A.board.mobileBase
  have t : A.board.mobileBase+A.portY = A.board.axis 10 := by
    norm_num [Board.axis,Board.mobileBase,Board.lift,board,portY]
    omega
  have f : 1200*A.s.unitZ+A.mobileW = A.board.S-A.board.inset 10 := by
    norm_num [Board.inset,board,mobileW]
    omega
  rw [add_zero,t,f] at k
  refine ⟨_,k,?_⟩
  rintro r i _ ⟨p,u,rfl⟩
  obtain ⟨l,w,b,d,_⟩ := v.room r i p u
  unfold mobileW at w
  apply A.board_good.in_mobile
  all_goals dsimp only [eastbound,board]; omega

def omissions (l : ℕ) := if l = 10 then P.sacrificed else ∅

theorem mounted_cores :
    ∃ S : ℕ → Regions, (∀ l, Size.Program.Block l → A.MountedCore l (P.omissions l) (S l)) ∧
      ∀ l k, Size.Program.Block l → Size.Program.Block k → l ≠ k → Apart (S l) (S k) := by
  obtain ⟨U,g⟩ := P.mounted_mobile
  let S (l : ℕ) := if l = 10 then U else A.railSites l
  have each (l) (h : Size.Program.Block l) : A.MountedCore l (P.omissions l) (S l) := by
    by_cases e : l = 10
    · subst l
      exact g
    simp only [S,omissions,ite_eq_right e]
    exact A.mounted_rail h e
  exact ⟨S,each,fun l k h w => (each l h).separate (each k w)⟩

end Assignment
end SquareHP.Rails.Instance
