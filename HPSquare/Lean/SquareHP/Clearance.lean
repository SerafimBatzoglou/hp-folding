module

public import SquareHP.Pitch

/-! In any cheap range of four numbers, one interval has no unnumbered
    boundary exception. Finding a number on a row then clears its range. -/
@[expose] public section
namespace SquareHP.Rails.Window
variable {n k base g : ℕ} {G : Grid n k} (W : Window G base g)
  {u v w a b : ℕ} {r : Fin 5}

def bad (outer : Bool) (r : Fin 5) (u : ℕ) :=
  ∃ a, W.atSlot r u a ∧ special outer a

theorem at_most_one (lt : u < v) (q : v ≤ 3) (x : W.bad false r u) (y : W.bad false r v) :
    False := by
  obtain ⟨a,xa,sa⟩ := x
  obtain ⟨b,xb,sb⟩ := y
  have := central_gap sa sb (W.increasing lt q xa xb)
  have := W.short (by omega) q xa xb
  omega

theorem at_most_two (uv : u < v) (vw : v < w) (p : w ≤ 3)
    (x : W.bad true r u) (y : W.bad true r v) (z : W.bad true r w) : False := by
  obtain ⟨a,xa,sa⟩ := x
  obtain ⟨b,xb,sb⟩ := y
  obtain ⟨c,xc,sc⟩ := z
  have := outer_gap sa sb (W.increasing uv (by omega) xa xb)
  have := outer_gap sb sc (W.increasing vw p xb xc)
  have := W.short (by omega) p xa xc
  omega

theorem clear (o c : Fin 5) :
    ∃ u, u ≤ 3 ∧ ¬ W.bad true o u ∧ ¬ W.bad false c u := by
  by_contra! none
  have clash (u v : ℕ) (uv : u < v) (h : v ≤ 3)
      (a : ¬W.bad true o u) (b : ¬W.bad true o v) : False :=
    W.at_most_one uv h (none u (by omega) a) (none v h b)
  have triple (u v w : ℕ) (p : u < v) (q : v < w) (h : w ≤ 3)
      (a : W.bad true o u) (b : W.bad true o v) (d : W.bad true o w) : False :=
    W.at_most_two p q h a b d
  by_cases a : W.bad true o 0
  · by_cases b : W.bad true o 1
    · exact clash 2 3 (by decide) le_rfl
        (triple 0 1 2 (by decide) (by decide) (by decide) a b)
        (triple 0 1 3 (by decide) (by decide) le_rfl a b)
    · exact triple 0 2 3 (by decide) (by decide) le_rfl a
        (by_contra (clash 1 2 (by decide) (by decide) b))
        (by_contra (clash 1 3 (by decide) le_rfl b))
  · exact triple 1 2 3 (by decide) (by decide) le_rfl
      (by_contra (clash 0 1 (by decide) (by decide) a))
      (by_contra (clash 0 2 (by decide) (by decide) a))
      (by_contra (clash 0 3 (by decide) le_rfl a))

theorem clean {j z : ℕ} (p : u ≤ 3) (q : z ≤ 3)
    (x : W.atSlot r u (number j z)) (outer : Bool) (b : v ≤ 3) : ¬ W.bad outer r v := by
  rintro ⟨a,y,s⟩
  exact number_clear q (W.short b p y x) (W.short p b x y) s

theorem same_block {i j x y : ℕ} (p : u ≤ 3) (q : v ≤ 3)
    (a : x ≤ 3) (b : y ≤ 3) (s : W.atSlot r u (number i x)) (t : W.atSlot r v (number j y)) :
    i = j := by
  have := W.short p q s t
  have := W.short q p t s
  unfold number at *
  omega

def numbered (t : ℕ) (r : Fin 5) (u : ℕ) :=
  ∃ j, j ≤ t ∧ ∃ z, z ≤ 3 ∧ W.atSlot r u (number j z)

theorem align {t : ℕ} (all : ∀ u, u ≤ 3 → W.numbered t r u) :
    ∃ j, j ≤ t ∧ ∀ u, u ≤ 3 → W.atSlot r u (number j u) := by
  obtain ⟨j,h,x,a,s⟩ := all 0 (by decide)
  have each (u) (p : u ≤ 3) : ∃ z, z ≤ 3 ∧ W.atSlot r u (number j z) := by
    obtain ⟨i,_,z,b,y⟩ := all u p
    rw [W.same_block p (by decide) b a y s] at y
    exact ⟨z,b,y⟩
  obtain ⟨y,b,d⟩ := each 1 (by decide)
  obtain ⟨z,c,e⟩ := each 2 (by decide)
  obtain ⟨w,f,k⟩ := each 3 le_rfl
  have a₁ := W.increasing (by decide) (by decide) s d
  have a₂ := W.increasing (by decide) (by decide) d e
  have a₃ := W.increasing (by decide) le_rfl e k
  unfold number at a₁ a₂ a₃
  rw [show x = 0 by omega] at s
  rw [show y = 1 by omega] at d
  rw [show z = 2 by omega] at e
  rw [show w = 3 by omega] at k
  refine ⟨j,h,fun u p => ?_⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

end SquareHP.Rails.Window
