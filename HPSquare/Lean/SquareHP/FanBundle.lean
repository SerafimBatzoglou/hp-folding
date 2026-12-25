module

public import SquareHP.BundleEnds
public import SquareHP.PaidPaths

/-! Turn the adjustment witness into an ordinary five-lane bundle
    at the requested physical position, including both boundaries. -/
@[expose] public section
namespace SquareHP.Draw

def southPort (x y : ℤ) (r : ℕ) : Site := (x+r-2,y)
def index5 (r : ℕ) : Fin 5 := ⟨r%5,by omega⟩
def cost5 (n : Fin 5 → ℕ) : Costs := fun r => n (index5 r)

theorem index5_val {r : ℕ} (h : r ≤ 4) : (index5 r).val = r :=
  Nat.mod_eq_of_lt (by omega)

def fallMap (x y : ℤ) (p : Site) : Site := (x+p.1,y-p.2)

def fanSites (x y : ℤ) (n : Fin 5 → ℕ) (f : Fin 5 → ℕ → Site) : Regions :=
  fun r p => ∃ t, t ≤ cost5 n r ∧ fallMap x y (f (index5 r) t) = p

structure Fall (x y z d : ℤ) (n : Costs) (S : Regions) : Prop where
  trace : Bundle (southPort x y) (southPort x z) n S
  box : ∀ r, r ≤ 4 → ∀ p, S r p → x-d ≤ p.1 ∧ p.1 ≤ x+d ∧ z ≤ p.2 ∧ p.2 ≤ y

theorem Five.fall {s : Rails.Size} {n f} (g : Five s.quarterZ s.depth n f)
    (x y : ℤ) :
    Fall x y (y-s.unitZ) (s.lambdaZ/16) (cost5 n) (fanSites x y n f) := by
  have inj : Function.Injective (fallMap x y) := by
    intro p q e
    simp only [fallMap,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  constructor
  · constructor
    · intro r hr
      refine ⟨Nat.succ_pos _,fun t => fallMap x y (f (index5 r) t),?_,?_,?_,?_,?_⟩
      · dsimp only
        rw [g.start]
        simp only [fallMap,southPort,offset,index5_val hr,Prod.mk.injEq]
        omega
      · dsimp only
        rw [Nat.add_sub_cancel,cost5,g.finish]
        simp only [fallMap,southPort,offset,index5_val hr,Prod.mk.injEq]
        have := s.quarterZ_eq
        omega
      · intro t ht
        have a := unit_cases (g.step (index5 r) t (Nat.lt_of_succ_lt_succ ht))
        apply neighbor
        dsimp only [fallMap]
        omega
      · intro t u lt h e
        exact lt.ne (g.unique _ _ _ _ (le_trans lt.le (Nat.le_of_lt_succ h))
          (Nat.le_of_lt_succ h) (inj e)).2
      exact fun t h => ⟨t,Nat.le_of_lt_succ h,rfl⟩
    rintro r i k j _ ⟨a,h,rfl⟩ ⟨b,w,e⟩
    have eq := congrArg Fin.val (g.unique _ _ _ _ h w (inj e.symm)).1
    rwa [index5_val i,index5_val j] at eq
  rintro r _ _ ⟨t,h,rfl⟩
  have := s.rectangle (index5 r) g h
  dsimp only [fallMap]
  omega

end SquareHP.Draw
