module

public import SquareHP.Ribbon

/-! Move all five paths at once. The allowed regions are carried
    along with the traces, including all of their endpoints. -/
@[expose] public section
namespace SquareHP.Draw

def imageRegions (g : Site → Site) (S : Regions) : Regions :=
  fun r p => ∃ q, S r q ∧ g q = p

def imageTable (g : Site → Site) (v : Positions) : Positions := fun r => g ∘ v r

theorem Ribbon.carry {c v a b S} (R : Ribbon c v a b S) (g : Site → Site)
    (inj : Function.Injective g) (step : ∀ p q, Adj p q → Adj (g p) (g q)) :
    Ribbon c (imageTable g v) a b (imageRegions g S) := by
  refine ⟨fun r hr => (R.lane r hr).transfer g inj step (fun p h => ⟨p,h,rfl⟩),?_⟩
  rintro r hr t ht _ ⟨x,u,rfl⟩ ⟨y,w,e⟩
  have := inj e
  subst y
  exact R.exclusive _ hr _ ht _ u w

def eastbound (x y : ℤ) (p : Site) : Site := (x+p.1,y+p.2-2)
def westbound (x y : ℤ) (p : Site) : Site := (x-p.1,y+2-p.2)

theorem Ribbon.toEast {c v a b S} (R : Ribbon c v a b S) (x y : ℤ) :
    Ribbon c (imageTable (eastbound x y) v) a b (imageRegions (eastbound x y) S) := by
  apply R.carry
  · intro p q e
    simp only [Draw.eastbound,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  intro p q h
  have e : eastbound x y q - eastbound x y p = q-p := by
    ext <;> simp only [Draw.eastbound,Prod.fst_sub,Prod.snd_sub] <;> omega
  unfold Adj
  exact e.symm ▸ (show q-p ∈ dirs from h)

theorem Ribbon.toWest {c v a b S} (R : Ribbon c v a b S) (x y : ℤ) :
    Ribbon c (imageTable (westbound x y) v) a b (imageRegions (westbound x y) S) := by
  apply R.carry
  · intro p q e
    simp only [Draw.westbound,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  intro p q h
  have e : westbound x y q - westbound x y p = p-q := by
    ext <;> simp only [Draw.westbound,Prod.fst_sub,Prod.snd_sub] <;> omega
  unfold Adj
  exact e.symm ▸ (show p-q ∈ dirs from adj_symm h)

end SquareHP.Draw
