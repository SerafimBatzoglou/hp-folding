module
public import TriAPX.ShortJoins

/-! Short cuts form strictly nested or disjoint intervals and no such
interval covers a long slot or either stub. -/
@[expose] public section
namespace TriAPX.Slots
variable {k i j x : ℕ}

theorem Short.ends (h : Short k i) : lo k i < hi k i ∧ hi k i < 16*k := by
  have a := h.lt
  have p := h.pos
  have b := arm_lt (show i-1 < 8*k by omega) true
  have d := arm_lt a false
  have ne : arm k (i-1) true ≠ arm k i false := fun e =>
    (by decide : true ≠ false) (arm_inj (by omega) a e).2
  unfold lo hi start finish
  omega

theorem Short.exclude (h : Short k i) {t : Bool} (b : j < 8*k)
    (e : i ≠ j+(if t then 1 else 0)) :
    lo k i ≠ arm k j t ∧ hi k i ≠ arm k j t := by
  have p := h.pos
  have a := h.lt
  have u : start k i ≠ arm k j t := by
    intro eq
    obtain ⟨s,rfl⟩ := arm_inj (show i-1 < 8*k by omega) b eq
    simp only [ite_true] at e
    omega
  have v : finish k i ≠ arm k j t := by
    intro eq
    obtain ⟨s,rfl⟩ := arm_inj a b eq
    exact e s
  unfold lo hi
  omega

def reserved (k x : ℕ) := x = 0 ∨ x = 16*k-1 ∨ x = 3 ∨ x = 4*k ∨ x = 14*k-1 ∨ x = 14*k

theorem Short.clear (h : Short k i) (r : reserved k x) : x < lo k i ∨ hi k i < x := by
  have a := h.lt
  have b := h.pos
  have c := h.G
  have d := h.L
  obtain ⟨s,t,g,u,l,v⟩ := openings (show 0 < k by omega)
  unfold start at g l
  unfold finish at u v
  have e : lo k i ≠ x ∧ hi k i ≠ x := by
    rcases r with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← s]; exact h.exclude (by omega) (by simp; omega)
    · rw [← t]; exact h.exclude (by omega) (by simp; omega)
    · rw [← l]; exact h.exclude (by omega) (by simp; omega)
    · rw [← u]; exact h.exclude (by omega) (by simp; omega)
    · rw [← g]; exact h.exclude (by omega) (by simp; omega)
    · rw [← v]; exact h.exclude (by omega) (by simp; omega)
  have := h.kind
  unfold shape at this
  unfold reserved at r
  omega

def laminar (a b c d : ℕ) := b < c ∨ d < a ∨ (a < c ∧ d < b) ∨ (c < a ∧ b < d)

theorem Short.nest (h : Short k i) (g : Short k j) (ne : i ≠ j) :
    laminar (lo k i) (hi k i) (lo k j) (hi k j) := by
  have a := g.lt
  have p := g.pos
  have u := h.exclude (j := j-1) (t := true) (by omega) (by simp; omega)
  have v := h.exclude (j := j) (t := false) a ne
  have m : lo k i ≠ lo k j ∧ lo k i ≠ hi k j ∧ hi k i ≠ lo k j ∧ hi k i ≠ hi k j := by
    unfold lo hi start finish at *
    omega
  clear u v
  have e := h.ends
  have f := g.ends
  have r := h.kind
  have s := g.kind
  unfold shape at r s
  unfold laminar
  rcases r with r|r|r|r <;> rcases s with s|s|s|s <;> omega

end TriAPX.Slots
