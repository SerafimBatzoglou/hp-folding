module

public import SquareHP.VisitList

/-! Convert the local boundary rules to exclusion on the whole
    drawing. A shuttle can meet only the departure of its source
    and the arrival of its destination inside visit regions. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i j r : ℕ} {S T : Regions}

def inVisit (i : ℕ) (S : Regions) := ∀ r, r ≤ 4 → ∀ p, S r p → P.atVisit i p

theorem diff_visit (m : i ∈ A.objects) (n : j ∈ A.objects) (ne : i ≠ j)
    (a : P.inVisit i S) (b : P.inVisit j T) : Apart S T := by
  intro r h s k p u v
  exact ne (P.meet_visit m n (a r h p u).1 (b s k p v).1)

theorem exit_visit (m : i ∈ A.objects) : P.inVisit i (P.exitSites i) := by
  intro r h p u
  have d := (P.visit_valid m).out_clear h u
  exact ⟨P.footprint_pass m (.inl d.1),d.1.1,d.1.2.1⟩

namespace VisitList
variable {P} {c : Costs} (V : P.VisitList c)

theorem arrival_visit (m : i ∈ A.objects) : P.inVisit i (V.L i) := by
  intro r h p u
  have d := ((V.paths i m).parts.left r h p u).1
  exact ⟨P.footprint_pass m (.inl d),d.1,d.2.1⟩

theorem core_visit (m : i ∈ A.objects) : P.inVisit i (V.C i) := by
  intro r h p u
  have d := (V.paths i m).parts.inner r h p u
  exact ⟨P.footprint_pass m d.1,d.2.1.le,d.2.2.le⟩

theorem h_core (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (w : j ∈ A.objects) :
    Apart (V.H i) (V.C j) := by
  intro r h s k p u v
  have d := (V.paths j w).parts.inner s k p v
  exact V.shuttles.visit i m n j w r h p u (P.footprint_pass w d.1) d.2.1 d.2.2

theorem h_left (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (w : j ∈ A.objects)
    {p : Site} (h : r ≤ 4) {s : ℕ} (k : s ≤ 4) (u : V.H i r p) (v : V.L j s p) :
    j = i+1 ∧ r = s ∧ p = westPort (P.colR j) (A.homeY j) r := by
  obtain ⟨a,l,b⟩ := V.arrival_visit w s k p v
  obtain ⟨_,t,g⟩ := (V.paths j w).parts.left s k p v
  rcases V.shuttles.ports i m n j w r h p u a l b with ⟨e,z⟩|⟨e,z⟩
  · subst j
    exact (t.ne (congrArg Prod.fst z).symm).elim
  subst j
  have q : p.1 = P.colR (i+1) := congrArg Prod.fst z
  have a := g q
  change p = westPort (P.colR (i+1)) (A.homeY (i+1)) s at a
  have eq := z.symm.trans a
  simp only [westPort,Prod.mk.injEq] at eq
  exact ⟨rfl,by omega,z⟩

theorem h_right (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (w : j ∈ A.objects)
    {p : Site} (h : r ≤ 4) {s : ℕ} (k : s ≤ 4) (u : V.H i r p) (v : P.exitSites j s p) :
    j = i ∧ r = s ∧ p = westPort (P.colL j) (A.homeY j) r := by
  obtain ⟨a,l,b⟩ := P.exit_visit w s k p v
  obtain ⟨_,t,g⟩ := (V.paths j w).parts.right s k p v
  rcases V.shuttles.ports i m n j w r h p u a l b with ⟨e,z⟩|⟨e,z⟩
  · subst j
    have q : p.1 = P.colL i := congrArg Prod.fst z
    have a := g q
    change p = westPort (P.colL i) (A.homeY i) s at a
    have eq := z.symm.trans a
    simp only [westPort,Prod.mk.injEq] at eq
    exact ⟨rfl,by omega,z⟩
  subst j
  exact (t.ne (congrArg Prod.fst z)).elim

end VisitList
end SquareHP.Rails.Instance.Assignment
