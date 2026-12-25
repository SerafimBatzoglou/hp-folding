module

public import SquareHP.Ports

/-! The page-component incidence graph is a forest, with exactly one
    distinct edge for each arm. -/
@[expose] public section
namespace SquareHP.Arms
open SimpleGraph
variable {w : Word} {n : ℕ} (A : Arms w n) (f : Fold w)

def bar (a : Fin n) : Sym2 (A.Node f) := s(A.port f a false, A.port f a true)

theorem changes (tail : Tailed w) {a r : Fin n} {u v : A.Node f}
    (h : s(u,v) = A.bar f a) :
    A.height f tail r u ≠ A.height f tail r v ↔ a = r := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases e : a = r
    · subst a
      have := A.rise f tail r
      omega
    · simp [e,A.flat f tail e]
  · by_cases e : a = r
    · subst a
      have := A.rise f tail r
      omega
    · simp [e,A.flat f tail e]

theorem bar_injective (tail : Tailed w) : Function.Injective (A.bar f) := by
  intro a b e
  have h := A.changes f tail (r := b) (u := A.port f a false)
    (v := A.port f a true) (a := b) e
  exact (A.changes f tail (a := a) rfl).mp (h.mpr rfl)

theorem common_page (tail : Tailed w) {a b : Fin n} (ne : a ≠ b)
    {p q : Bool} (one : A.port f a p = A.port f b p)
    (two : A.port f a q = A.port f b q) : p = q := by
  by_contra h
  apply ne
  apply A.bar_injective f tail
  unfold bar
  cases p <;> cases q <;> first | contradiction | rw [one,two]

def incidence (tail : Tailed w) : SimpleGraph (A.Node f) where
  Adj u v := ∃ a, s(u,v) = A.bar f a
  symm := ⟨by rintro u v ⟨a,e⟩; exact ⟨a,Sym2.eq_swap.trans e⟩⟩
  loopless := by
    constructor
    rintro u ⟨a,e⟩
    exact ((A.changes f tail (r := a) e).mpr rfl) rfl

theorem bar_mem (tail : Tailed w) (a : Fin n) :
    A.bar f a ∈ (A.incidence f tail).edgeSet :=
  show (A.incidence f tail).Adj (A.port f a false) (A.port f a true) from ⟨a,rfl⟩

theorem cross (tail : Tailed w) {u v : A.Node f} (p : (A.incidence f tail).Walk u v)
    (r : Fin n) (h : A.height f tail r u ≠ A.height f tail r v) :
    A.bar f r ∈ p.edges := by
  induction p with
  | nil => exact False.elim (h rfl)
  | @cons u z v t p ih =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons]
    by_cases e : A.height f tail r u = A.height f tail r z
    · exact Or.inr (ih (e ▸ h))
    · obtain ⟨a,g⟩ := t
      exact Or.inl (by rw [g,(A.changes f tail g).mp e])

theorem bridge (tail : Tailed w) (a : Fin n) : (A.incidence f tail).IsBridge (A.bar f a) := by
  unfold bar
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  apply A.cross f tail p
  have := A.rise f tail a
  omega

theorem forest (tail : Tailed w) : (A.incidence f tail).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro u v ⟨a,e⟩
  rw [e]
  exact A.bridge f tail a

end SquareHP.Arms
