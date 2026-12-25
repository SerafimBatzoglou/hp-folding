module

public import HP3D.SixBundle

/-! Bundle all joins of a panel. Only enabled boundaries need the full neighboring windows. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns
noncomputable section
namespace FaceRows

variable {ι : Type} {t : Sample} {F : FaceRows ι t} {s : ℕ}
  {i : ι} {x : ℤ} {l : Line} {gate : ℤ → Bool}

def supported (F : FaceRows ι t) (s : ℕ) (i : ι) (x : ℤ) (l : Line) (gate : ℤ → Bool) :=
  ∀ u, l.Source x u → gate u = true →
    Nonempty (F.Neighbors i (fun b : Fin s => u+b.val))

theorem collect (h : regular l)
    (present : ∀ u, l.Source x u → ∀ b : Fin s,
      (F.panel i).line.Source ((F.panel i).left b) (u+b.val))
    (g : F.supported s i x l gate) :
    ∃ v : Tickets ι s, F.Bundle i l x gate v := by
  induction l generalizing x with
  | last c =>
    refine ⟨[],by simp,rfl,le_refl _,?_⟩
    intro a D _
    exact ⟨0,by simp [cash],keep (c.placed _ _) _⟩
  | cons c w l ih =>
    have t : ∀ u, l.Source (x+c.n) u → (Line.cons c w l).Source x u :=
      fun u h => (Line.source_cons ..).mpr (.inr h)
    have z : (Line.cons c w l).Source x (x+c.n-1) :=
      (Line.source_cons ..).mpr (.inl rfl)
    obtain ⟨a,b,d,e,j⟩ := ticket (x:=fun f : Fin s => x+c.n-1+f.val)
      (present _ z) h.1 (g _ z)
    obtain ⟨v,p,q,r,y⟩ := ih h.2 (fun u h => present _ (t u h)) (fun u h => g _ (t u h))
    refine ⟨a++v,?_,?_,?_,grow j y⟩
    · intro o e
      exact (List.mem_append.mp e).elim (b _) (p _)
    · rw [along,← q,weight,List.map_append,List.sum_append]
      exact congrArg (· + weight v) d
    rw [along,hhCount,List.map_append,List.sum_append]
    exact Nat.add_le_add e r

theorem shifted (l : Line) (x u y : ℤ) (h : l.Source x u) :
    l.Source (x+y) (u+y) := by
  induction l generalizing x with
  | last c => exact (h trivial).elim
  | cons c w l ih =>
    rw [Line.source_cons] at h ⊢
    rcases h with r|r
    · left; omega
    right
    rw [show x+y+c.n=x+c.n+y by omega]
    exact ih _ r

theorem panel_bundle (h : regular (F.panel i).line)
    (g : F.supported s i (F.panel i).x (F.panel i).line gate) :
    ∃ v : Tickets ι s, F.Bundle i (F.panel i).line (F.panel i).x gate v :=
  collect h (fun _ m _ => shifted _ _ _ _ m) g

end FaceRows
end

end Tiles

end HP3D.Profile.Runs
