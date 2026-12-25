module

public import HP3D.AllocateEdges

/-! Undirected event accounting by transporting a debit to its affected endpoint. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

def meet (m : Move) (p q : Event) (z : Scene) := p z ∧ q (m.go z)
def restrict (p q : Event) (z : Scene) := p z ∧ q z

variable (L : Limit) (m : Move) (p q : Event)

theorem prob_iff (v : ∀ᶠ z in bulk, p z ↔ q z) : prob L p = prob L q := by
  apply congr L (Fixed.flag p) (Fixed.flag q)
  filter_upwards [v] with z h
  simp only [flag,h]

theorem prob_le (v : ∀ᶠ z in bulk, p z → q z) : prob L p ≤ prob L q := by
  apply compare L (Fixed.flag p) (Fixed.flag q)
  filter_upwards [v] with z h
  by_cases b : p z
  · simp [flag,b,h b]
  unfold flag; rw [ite_eq_right b]; split <;> norm_num

theorem exchange : prob L (meet m p q) = prob L (meet m.inverse q p) := by
  rw [← m.prob_shift L (meet m.inverse q p)]
  apply prob_iff
  filter_upwards [m.undo] with z h
  simp only [meet,h,and_comm]

variable {p q : Event} {z : Scene}

theorem flag_on (e : p z) : flag p z = 1 := ite_eq_left e
theorem flag_off (e : ¬p z) : flag p z = 0 := ite_eq_right e
theorem flag_ge (p : Event) (z : Scene) : 0 ≤ flag p z := by unfold flag; split <;> norm_num
theorem flag_le (p : Event) (z : Scene) : flag p z ≤ 1 := by unfold flag; split <;> norm_num

def loose (z : Scene) := F z ∧ M (below.go z)
theorem loosen (h : candidate z) : loose z := ⟨h.1,(wall_iff.mp h.2).1⟩

variable (w : Way)

theorem side_charge : ∀ᶠ z in bulk,
    flag (meet (other w) candidate candidate) z ≤ initial (other w) z +
      flag (meet (other w) change loose) z + flag (meet (other w) loose change) z := by
  filter_upwards [survive,(other w).via survive,opposite_pay w] with z a b c
  have d := initial_pos (other w) z
  have e := flag_ge (meet (other w) change loose) z
  have g := flag_ge (meet (other w) loose change) z
  by_cases h : meet (other w) candidate candidate z
  · rw [flag_on h]
    by_cases u : change z
    · rw [flag_on (p:=meet (other w) change loose) ⟨u,loosen h.2⟩]
      linarith only [d,g]
    by_cases v : change ((other w).go z)
    · rw [flag_on (p:=meet (other w) loose change) ⟨loosen h.1,v⟩]
      linarith only [d,e]
    rw [initial_on h.1.1 h.2.1]
    exact (c (a h.1 u) (b h.2 v)).trans ((le_add_of_nonneg_right e).trans
      (le_add_of_nonneg_right g))
  rw [flag_off h]
  exact add_nonneg (add_nonneg d e) g

theorem side_bound : prob L (meet (other w) candidate candidate) ≤
    mean L (initial (other w)) + 2*prob L (meet (other w) change loose) := by
  have a := fixed_initial (other w)
  have b := Fixed.flag (meet (other w) change loose)
  have c := Fixed.flag (meet (other w) loose change)
  have d := compare L (Fixed.flag _) ((a.add b).add c) (side_charge w)
  rw [add L (a.add b) c,add L a b] at d
  have u : prob L (meet (other w) loose change) = prob L (meet (other w) change loose) :=
    exchange L (other w) loose change
  unfold prob at *
  linarith only [d,u]

end Scene
end
end HP3D.Profile
