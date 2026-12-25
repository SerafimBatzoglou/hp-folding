module

public import HP3D.SixLine

/-! The total row footprint lies between the prescribed abscissae. Only a source pair may leave its row and it must stay above level two when doing so. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns
namespace Line

abbrev Permission := ℤ → ℤ → Prop

def link (P : Permission) (u z l r : ℤ) : Set Cell := {w |
  (w 0=u ∨ w 0=u+1) ∧ P u (w 2) ∧
    (w 2=z → (w 0=u → l ≤ w 1) ∧ (w 0=u+1 → r ≤ w 1)) ∧
    (w 2≠z → 3 ≤ w 1)}

def box (P : Permission) (x z : ℤ) : Line → Set Cell
  | .last c => c.area x z
  | .cons c _ s =>
    c.area x z ∪ link P (x+c.n-1) z c.last s.first.first ∪ box P (x+c.n) z s

variable {P : Permission} {x z : ℤ} {s : Line} {w : Cell}

theorem bounds (h : w ∈ box P x z s) :
    x ≤ w 0 ∧ w 0 < x+s.len ∧ 0 ≤ w 1 ∧
    (w 0=x → w 2=z ∧ w 1 ≤ s.first.first) ∧
    (w 0=x+s.len-1 → w 2=z ∧ w 1 ≤ s.final.last) ∧
    (w 2=z → w 1 ≤ 2 ∨ ∃ u, s.Source x u ∧ (w 0=u ∨ w 0=u+1)) ∧
    (w 2≠z → 3 ≤ w 1 ∧ ∃ u, s.Source x u ∧ (w 0=u ∨ w 0=u+1) ∧ P u (w 2)) := by
  induction s generalizing x with
  | last c =>
    obtain ⟨a,b,d,e,g,j,k⟩ := c.bounds h
    exact ⟨b,d,e,fun i => ⟨a,j i⟩,fun i => ⟨a,k i⟩,fun _ => .inl g,fun v => (v a).elim⟩
  | cons c a s ih =>
    have := c.wide
    have := s.wide
    simp only [first,final,len,Nat.cast_add]
    rcases h with (h|h)|h
    · obtain ⟨a,b,d,e,g,j,k⟩ := c.bounds h
      exact ⟨b,by omega,e,fun i => ⟨a,j i⟩,by intro; omega,fun _ => .inl g,fun v => (v a).elim⟩
    · obtain ⟨l,t,m,q⟩ := h
      have b := c.normal
      have d := s.first.normal
      have y : 0 ≤ w 1 := by by_cases u : w 2=z <;> omega
      have g := (source_cons c a s x _).mpr (.inl rfl)
      exact ⟨by omega,by omega,y,by intro; omega,by intro; omega,
        fun _ => .inr ⟨_,g,l⟩,fun e => ⟨q e,_,g,l,t⟩⟩
    obtain ⟨l,t,m,_,j,u,r⟩ := ih h
    refine ⟨by omega,by omega,m,by intro; omega,fun e => j (by omega),?_,?_⟩
    · intro v
      rcases u v with d|⟨i,p,b⟩
      · exact .inl d
      exact .inr ⟨i,(source_cons ..).mpr (.inr p),b⟩
    intro v
    obtain ⟨g,i,p,b⟩ := r v
    exact ⟨g,i,(source_cons ..).mpr (.inr p),b⟩

end Line

end Tiles

end HP3D.Profile.Runs
