module

public import HP3D.TubeLow

/-! Exact-length closing for two overlapping arms. A straight climb aligns the tips or leaves room for the short crossing on the final level. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

variable {x x' : ℤ} {u v : Level} {n : ℕ}

def Closed (x x' : ℤ) (u v : Level) (n : ℕ) :=
  Wire (sky x x' u v) (u.atX x) (v.atX x') n 10

theorem Closed.symm (h : Closed x x' u v n) : Closed x' x v u n := by
  unfold Closed sky at *
  rw [Set.union_comm]
  exact Face.flip h

theorem raise_to (d : beside x x') (y : ℤ) (a : u.y ≤ y)
    {m k : ℕ} (e : (n:ℤ) = y-u.y+m) (b : k ≤ 9)
    (h : Wire (sky x x' ⟨y,u.f⟩ v) (base x y u.f) (v.atX x') m k) :
    Closed x x' u v n := by
  let r := (y-u.y).toNat
  have g := upright x u.y (railZ u.f) r
  have z : u.y+r=y := by unfold r; omega
  rw [z] at g
  have l := g.append h (by
    rintro p ⟨i,j,_,w⟩ (⟨_,_,_,s,t⟩|f)
    · exact t (le_antisymm (w.trans z.le) s)
    exact False.elim (d.ne (i.symm.trans f.1)))
  rw [show r+m=n by unfold r; omega] at l
  apply l.mono _ (by omega)
  rintro p (⟨i,j,t,w⟩|g|g)
  · left
    refine ⟨i,?_,?_,t,fun h => Face.coords _ _ _ _ i h j⟩
    all_goals rw [j]; cases u.f <;> decide
  · left
    refine ⟨g.1,g.2.1,g.2.2.1,a.trans g.2.2.2.1,?_⟩
    intro w
    have s : y ≤ p 1 := g.2.2.2.1
    have t : y=u.y := by omega
    have i : p = base x y u.f := g.2.2.2.2 (show p 1 = y by omega)
    rw [t] at i
    exact i
  exact .inr g

theorem close (d : beside x x') (a : Room u v n) : Closed x x' u v n := by
  obtain ⟨e,g⟩ := a
  by_cases rail : u.f = v.f
  · apply raise_to d v.y e (m:=n-(v.y-u.y).toNat) (k:=5) (by omega) (by decide)
    rw [rail]
    exact same d v _ (by omega)
  have rev : v.f = !u.f := by cases p : u.f <;> cases q : v.f <;> simp_all
  rcases g with l|⟨l,h⟩|⟨l,h,f⟩
  · apply raise_to d v.y e (m:=n-(v.y-u.y).toNat) (k:=8) (by omega) (by decide)
    have b : 4 ≤ n-(v.y-u.y).toNat := by omega
    obtain ⟨y,t⟩ := v
    cases p : u.f
    · simp only [p,Bool.not_false] at rev
      change t=true at rev
      subst t
      rw [sky,Set.union_comm]
      exact Face.flip (high (Or.symm d) _ _ b)
    simp only [p,Bool.not_true] at rev
    change t=false at rev
    subst t
    exact high d _ _ b
  · apply raise_to d (v.y-1) (by omega) (m:=4) (k:=4) (by omega) (by decide)
    have c := traverse d (v.y-1) u.f
    rw [sub_add_cancel,← rev] at c
    exact c
  apply raise_to d (v.y-1) (by omega) (m:=3) (k:=3) (by omega) (by decide)
  rw [f]
  have j : v.f = false := by rw [rev,f]; rfl
  have c := fast d (v.y-1)
  rw [sub_add_cancel,← j] at c
  rw [show v.atX x' = pt x' v.y (-2) by simp [Level.atX,base,j,railZ]]
  exact c

theorem connector (d : beside x x') (h : Room u v n ∨ Room v u n) : Closed x x' u v n :=
  h.elim (close d) (fun e => (close (Or.symm d) e).symm)

end Tube

end HP3D.Profile.Runs.Returns
