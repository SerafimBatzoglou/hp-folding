module
public import TriAPX.LocalBudget

/-! Give every role a level by looking up its first user. Variables
shared by several clauses stay on one level. -/
@[expose] public section
namespace TriAPX.Formula
open Finset
variable {v n t : ℕ} (F : Formula v n)

abbrev PerClause := (Test × Fin 3) ⊕ (Test ⊕ Advance)

def demand (i : Fin n) : PerClause → F.DiskId
  | .inl (u,k) => .inl (F.center i u,k)
  | .inr u => .inr (i,u)

theorem demandCount : Fintype.card PerClause = 242 := by
  simp only [PerClause,Test,Advance,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem demanded {i : Fin n} {x : F.DiskId} (h : i ∈ F.users x) :
    ∃ u, F.demand i u = x := by
  rcases x with ⟨j|⟨a,b⟩,k⟩|⟨a,u⟩
  · have g : j.val ∈ (F i).vars := (mem_filter.mp h).2
    simp only [Clause.vars,mem_insert,mem_singleton] at g
    rcases g with e|e|e
    · exact ⟨.inl (.inl 0,k),congrArg (fun y : ↥F.live => Sum.inl (Sum.inl y,k))
        (Subtype.ext e.symm)⟩
    · exact ⟨.inl (.inl 1,k),congrArg (fun y : ↥F.live => Sum.inl (Sum.inl y,k))
        (Subtype.ext e.symm)⟩
    exact ⟨.inl (.inl 2,k),congrArg (fun y : ↥F.live => Sum.inl (Sum.inl y,k))
      (Subtype.ext e.symm)⟩
  · have e : i = a := mem_singleton.mp h
    subst a
    exact ⟨.inl (.inr b,k),rfl⟩
  have e : i = a := mem_singleton.mp h
  subst a
  exact ⟨.inr u,rfl⟩

theorem used (x : F.DiskId) : (F.users x).Nonempty := by
  rcases x with ⟨j|⟨a,b⟩,k⟩|⟨a,u⟩
  · obtain ⟨i,m,h⟩ := mem_biUnion.mp j.property
    exact ⟨i,mem_filter.mpr ⟨m,h⟩⟩
  · exact ⟨a,mem_singleton_self _⟩
  exact ⟨a,mem_singleton_self _⟩

def firstUser (x : F.DiskId) := (F.users x).min' (F.used x)

theorem firstUses (x : F.DiskId) : F.firstUser x ∈ F.users x :=
  min'_mem _ _

def Independent (level : Fin n → Fin t) :=
  ∀ i j, ∀ x ∈ (F i).vars, x ∈ (F j).vars → level i = level j

variable {level : Fin n → Fin t}

theorem sameLevel (ok : F.Independent level) {i : Fin n} {x : F.DiskId}
    (h : i ∈ F.users x) : level (F.firstUser x) = level i := by
  have g := F.firstUses x
  rcases x with ⟨j|⟨a,b⟩,k⟩|⟨a,u⟩
  · exact ok _ _ j.val (mem_filter.mp g).2 (mem_filter.mp h).2
  · exact congrArg level ((mem_singleton.mp g).trans (mem_singleton.mp h).symm)
  exact congrArg level ((mem_singleton.mp g).trans (mem_singleton.mp h).symm)

end TriAPX.Formula
