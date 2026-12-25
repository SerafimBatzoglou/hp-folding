module

public import SquareHP.Directions
public import SquareHP.Hairpin

/-! Join the left turn, the entire eastward sweep and the right turn.
    Both ends face west. Opposite lane corrections cancel exactly. -/
@[expose] public section
namespace SquareHP.Draw

def loopSites (x z c d y u v : ℤ) (S : Regions) : Regions :=
  mergeSites (mergeSites (leftTurn x c y u) S) (rightTurn z d u v)

def loopLength (x z c d y v : ℤ) (n : ℕ) := (2*(x-c+d-z)+(v-y)).toNat+n

structure LoopSpace (x z c d y u v : ℤ) (R : Site → Prop) (T : Regions) : Prop where
  room : ∀ r, r ≤ 4 → ∀ p, T r p →
    (c-2 ≤ p.1 ∧ p.1 ≤ x ∧ y-2 ≤ p.2 ∧ p.2 ≤ u+2 ∧ (p.1 = x →
      p = westPort x y r ∨ p = eastPort x u r)) ∨
    (x ≤ p.1 ∧ p.1 ≤ z ∧ R p ∧ (p.1 = x → p = eastPort x u r) ∧
      (p.1 = z → p = eastPort z u r)) ∨
    (z ≤ p.1 ∧ p.1 ≤ d+2 ∧ u-2 ≤ p.2 ∧ p.2 ≤ v+2 ∧ (p.1 = z →
      p = eastPort z u r ∨ p = westPort z v r))

variable {x z c d y u v : ℤ} {n : ℕ} {R : Site → Prop}

theorem round_trip (ord : x < z) (w : c+10 < x) (e : z+10 < d)
    (h : y+10 < u) (k : u+10 < v) (a : Across x z u n R) :
    ∃ T, Bundle (westPort x y) (westPort z v) (fun _ => loopLength x z c d y v n) T ∧
      LoopSpace x z c d y u v R T := by
  obtain ⟨S,b,g⟩ := a.forward
  have l := left_return w h
  have r := right_return e k
  have f : Touch (leftTurn x c y u) S (eastPort x u) := by
    intro i j o t p s m
    have := left_room w h j s
    have := g o t p m
    simp only [westPort,eastPort,Prod.ext_iff] at *
    omega
  have q : Touch (mergeSites (leftTurn x c y u) S) (rightTurn z d u v) (eastPort z u) := by
    intro i j o t p s m
    have := right_room e k t m
    rcases s with b|b
    · have := left_room w h j b
      omega
    have := g i j p b
    simp only [westPort,eastPort,Prod.ext_iff] at *
    omega
  have full := (l.join b f).join r q
  refine ⟨loopSites x z c d y u v S,full.recost ?_,⟨?_⟩⟩
  · intro i t
    unfold leftCost rightCost loopLength
    omega
  intro i t p j
  rcases j with (s|s)|s
  · exact .inl (left_room w h t s)
  · obtain ⟨b,l,r,h,k⟩ := g i t p s
    exact .inr (.inl ⟨l,r,b,h,k⟩)
  exact .inr (.inr (right_room e k t s))

end SquareHP.Draw
