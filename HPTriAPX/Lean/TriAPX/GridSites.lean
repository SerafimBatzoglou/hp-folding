module
public import TriAPX.GridRun

/-! Separating the horizontal links from all cell interiors. The two
end links have different lengths. -/
@[expose] public section
namespace TriAPX.Patch.Grid
variable (G : Grid) {z : Site}

def Link (z : Site) := z.2 = G.y ∧ ∀ j : ℤ, 1 ≤ j → G.h ≤ |z.1-j*G.s|

theorem firstLink (v : G.beginPath.path.visits z) : G.Link z := by
  have h : 0 ≤ z.1 ∧ z.1 ≤ G.edge 0 ∧ z.2 = G.y := Across.flatSites _ v
  have := G.size
  simp only [edge,Int.natCast_zero,zero_mul,zero_add] at h
  refine ⟨h.2.2,?_⟩
  intro j l
  have := le_mul_of_one_le_left (show 0 ≤ G.s by omega) l
  rw [abs_eq_max_neg]
  omega

theorem laterLink {i : ℕ} (v : (G.gap i).path.visits z) : G.Link z := by
  have h : G.edge i ≤ z.1 ∧ z.1 ≤ G.left i ∧ z.2 = G.y := Across.flatSites _ v
  have := G.size
  unfold edge left at h
  refine ⟨h.2.2,?_⟩
  intro j _
  rw [abs_eq_max_neg]
  rcases le_or_gt j (i : ℤ) with l|l
  · have := mul_le_mul_of_nonneg_right l (show 0 ≤ G.s by omega)
    omega
  have := mul_le_mul_of_nonneg_right (show (i : ℤ)+1 ≤ j by omega) (show 0 ≤ G.s by omega)
  omega

theorem sites {n : ℕ} (v : (G.run n).path.visits z) :
    G.Link z ∨ ∃ i, i < n ∧ (G.cell i).path.visits z := by
  induction n with
  | zero => exact Or.inl (G.firstLink v)
  | succ i ih =>
    rw [run,Across.joinSites,Across.joinSites] at v
    rcases v with (h|h)|h
    · rcases ih h with a|⟨k,b,t⟩
      · exact Or.inl a
      exact Or.inr ⟨k,by omega,t⟩
    · exact Or.inl (G.laterLink h)
    exact Or.inr ⟨i,Nat.lt_succ_self _,h⟩

theorem totalSites {n : ℕ} {Z : ℤ} {last : ((n : ℤ)+1)*G.s = Z}
    (v : (G.total n Z last).path.visits z) :
    (z.2 = G.y ∧ ∀ j : ℤ, 1 ≤ j → j ≤ n → G.h ≤ |z.1-j*G.s|) ∨
    ∃ i, i < n ∧ (G.cell i).path.visits z := by
  rw [total,Across.joinSites] at v
  rcases v with a|a
  · rcases G.sites a with h|t
    · exact Or.inl ⟨h.1,fun j l _ => h.2 j l⟩
    exact Or.inr t
  have h : G.edge n ≤ z.1 ∧ z.1 ≤ Z ∧ z.2 = G.y := Across.flatSites _ a
  refine Or.inl ⟨h.2.2,?_⟩
  intro j _ u
  have := G.size
  have := mul_le_mul_of_nonneg_right u (show 0 ≤ G.s by omega)
  unfold edge at h
  rw [abs_eq_max_neg]
  omega

end TriAPX.Patch.Grid
