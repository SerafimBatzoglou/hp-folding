module

public import SquareFold.Bonuses

/-! The double-partner move uses two already certified layers. Its
intermediate rung is not assumed to have two H's. Only the final slide
issues claims. -/
@[expose] public section
namespace SquareFold.Rung
open SquareHP

variable {d e h r n R : ℤ} {F I G J F' I' G' J' : Prop}

/-- Increase the available rays and forget arbitrary output promises. -/
def Lane.change (p : Lane d h 0 F G) (f : F → F') (g : G' → G) : Lane d h 0 F' G' where
  path := p.path
  up := p.up
  span := p.span
  start := p.start
  finish := p.finish
  unique := p.unique
  step := p.step
  band := p.band
  bottom i l u eq := ⟨f (p.bottom i l u eq).1,(p.bottom i l u eq).2⟩
  top i l u eq := ⟨fun e => (p.top i l u eq).1 (g e),(p.top i l u eq).2⟩

def Layer.change (p : Layer d e h 0 F I G J)
    (f : F → F') (i : I → I') (g : G' → G) (j : J' → J) :
    Layer d e h 0 F' I' G' J' where
  left := p.left.change f g
  right := p.right.change i j
  apart := p.apart

def Layer.reverse (p : Layer d e h 0 F I G J) :
    Layer e d h 0 I F J G where
  left := p.right
  right := p.left
  apart i j il ir jl jr eq := by
    apply p.apart j i jl jr il ir
    rw [eq,reflect_twice]

/-- d is the advance to X less the last two steps. e is the advance
to the first Y. A long, even e needs a clear ray or a long d. -/
def prepare (d e : ℤ) (I : Prop) [Decidable I]
    (hd : 2 ≤ d) (he : 2 ≤ e) (par : d%2 = e%2)
    (permit : e%2 = 1 ∨ e=2 ∨ I ∨ 4 ≤ d) :
    Σ h : ℤ, Layer d e h 0 False I (2 < (2:ℤ)) True := by
  by_cases odd : e%2 = 1
  · let p := pair (tall d 3 (by omega) (by omega) (by omega))
                  (tall e 3 (by omega) (by omega) (by omega))
    exact ⟨3,p.change id False.elim (fun _ => trivial) id⟩
  by_cases both : 4 ≤ d ∧ 4 ≤ e
  · let p := pair (tall d 4 (by omega) both.1 (by omega))
                  (tall e 4 (by omega) both.2 (by omega))
    exact ⟨4,p.change id False.elim (fun _ => trivial) id⟩
  have clear : I ∨ e=2 := by
    rcases permit with o|q|f|l
    · contradiction
    · exact Or.inr q
    · exact Or.inl f
    · exact Or.inr (by omega)
  let p := pair (link d hd (by omega) False) (link e he (by omega) I)
  exact ⟨2,p.change id id (fun h => False.elim (by omega)) (fun _ => clear)⟩

namespace Layer
variable (p : Layer d e h 0 False I (2 < (2:ℤ)) True)
variable {M : ℤ → Prop}

def partners (hr : 2 ≤ r) (even : r%2 = 0) :
    Layer (d+2) (e+r) (h+1) 1 False I False (r=2) :=
  p.stack (slideRight 2 r (by decide) hr (by decide) even)

def partnersRev (hr : 2 ≤ r) (even : r%2 = 0) :
    Layer (e+r) (d+2) (h+1) (-1) I False (r=2) False :=
  p.reverse.stack (slideLeft r 2 hr (by decide) even (by decide))

theorem zero {d e h x : ℤ} (a : Layer d e h x F I G J) (n R : ℤ) (M : ℤ → Prop) :
    a.Pays n R M 0 := ⟨∅,by simp,by simp⟩

theorem pays_partners (hr : 2 ≤ r) (even : r%2 = 0)
    (room : d+2+(e+r) < R) (outer : R < n)
    (X : M (d+2)) (Y₁ : M (R-e)) (Y₂ : M (R-(e+r))) :
    (p.partners hr even).Pays n R M (1+point (R-(d+2)-(e+r))) := by
  have hd := p.left.span
  have he := p.right.span
  let q := slideRight 2 r (by decide) hr (by decide) even
  have v : q.Pays n (R-d-e) (fun i => M (d+i)) (1+point (R-d-e-2-r)) :=
    q.pays_right (by omega) (by omega) (by decide) hr
      (by rwa [show d+(R-d-e)=R-e by omega])
      X (by rwa [show d+(R-d-e-r)=R-(e+r) by omega])
  have z := p.pays_stack q room (p.zero n R M) v
  rw [Nat.zero_add,show R-d-e-2-r=R-(d+2)-(e+r) by omega] at z
  exact z

theorem pays_partnersRev (hr : 2 ≤ r) (even : r%2 = 0)
    (room : e+r+(d+2) < R) (outer : R < n)
    (X : M (R-(d+2))) (Y₁ : M e) (Y₂ : M (e+r)) :
    (p.partnersRev hr even).Pays n R M (1+point (R-(e+r)-(d+2))) := by
  have hd := p.left.span
  have he := p.right.span
  let q := slideLeft r 2 hr (by decide) even (by decide)
  have v : q.Pays n (R-e-d) (fun i => M (e+i)) (1+point (R-e-d-r-2)) :=
    q.pays_left (by omega) (by omega) hr (by decide)
      (by rwa [add_zero]) Y₂
      (by rwa [show e+(R-e-d-2)=R-(d+2) by omega])
  have z := p.reverse.pays_stack q room (p.reverse.zero n R M) v
  rw [Nat.zero_add,show R-e-d-r-2=R-(e+r)-(d+2) by omega] at z
  exact z

end Layer
end SquareFold.Rung
