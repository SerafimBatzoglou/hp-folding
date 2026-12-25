module
public import TriAPX.Owners

/-! Number each disk by its role, in backbone order. For a given level
a wall label names a turn, a supply or a position irrelevant to this level. -/
@[expose] public section
namespace TriAPX
open Finset
variable {v n p d : ℕ} {w : Word} {F : Formula v n} {P : Plan w}

structure Roster (F : Formula v n) (L : Level w p) where
  slot : Fin L.n ≃ F.DiskId
  rows : Formula.Rows n
  right : ℕ → Option (ℕ ⊕ F.ColumnId)
  left : ℕ → Option ℕ

namespace Roster
variable {L : Level w p} (B : Roster F L)

def fetch (x : F.DiskId) := L.item (B.slot.symm x)

def rightList (i : ℕ) : Finset (Fin n) :=
  match B.right i with
  | none => ∅
  | some (.inl t) => B.rows.onTurn t
  | some (.inr x) => F.clients x

def leftList (i : ℕ) : Finset (Fin n) :=
  match B.left i with
  | none => ∅
  | some t => B.rows.onTurn t

def incidence (P : Plan w) (h : F.Bounded d) : Incidence L P.W P.V n d where
  unit j := F.users (B.slot j)
  right := B.rightList
  left := B.leftList
  disk j := F.users_bound h _
  x i _ := by
    have := h.1
    unfold rightList
    split
    · simp
    · exact (B.rows.turn_bound _).trans (by omega)
    · exact (F.clients_bound h _).trans (by omega)
  y i _ := by
    have := h.1
    unfold leftList
    split
    · simp
    · exact (B.rows.turn_bound _).trans (by omega)

include B in
theorem density : L.n ≤ 242*n := by
  have t := Fintype.card_congr B.slot
  rw [Fintype.card_fin] at t
  exact t.trans_le F.disks

variable {i : Fin n}

theorem disk (P : Plan w) (h : F.Bounded d) {x : F.DiskId} (hx : i ∈ F.users x) :
    ((B.incidence P h).needs i).disk (B.fetch x) := by
  refine ⟨B.slot.symm x,rfl,?_⟩
  change i ∈ F.users (B.slot (B.slot.symm x))
  rwa [Equiv.apply_symm_apply]

/-- The two turn indices of a physical row may occur in either order. -/
structure RowAt (S : Stripe P) (r : Formula.RowId n) : Prop where
  turns : (B.right S.ix = some (.inl (B.rows.number r)) ∧
              B.left S.iy = some (B.rows.number r+1)) ∨
          (B.right S.ix = some (.inl (B.rows.number r+1)) ∧
              B.left S.iy = some (B.rows.number r))
  tests : ∀ j, ∃ u, S.item j = B.fetch (.inr (r.1,u))

theorem RowAt.uses {B : Roster F L} {r : Formula.RowId n} {S : Stripe P}
    (m : B.RowAt S r) (h : F.Bounded d) : S.Uses ((B.incidence P h).needs r.1) := by
  have a := B.rows.incident (i := r) (t := B.rows.number r) (Or.inl rfl)
  have b := B.rows.incident (i := r) (t := B.rows.number r+1) (Or.inr rfl)
  refine ⟨?_,?_,?_⟩
  · change r.1 ∈ B.rightList S.ix
    rcases m.turns with ⟨u,_⟩|⟨u,_⟩ <;> rw [rightList,u]
    · exact a
    exact b
  · change r.1 ∈ B.leftList S.iy
    rcases m.turns with ⟨_,u⟩|⟨_,u⟩ <;> rw [leftList,u]
    · exact b
    exact a
  intro j
  obtain ⟨_,eq⟩ := m.tests j
  rw [eq]
  exact B.disk P h (mem_singleton_self _)

def AtColumn (A : Column P) (x : F.ColumnId) :=
  A.disk = B.fetch (.inl x) ∧ B.right A.index = some (.inr x)

theorem AtColumn.uses {B : Roster F L} {A : Column P} {x : F.ColumnId}
    (m : B.AtColumn A x) (h : F.Bounded d) (own : i ∈ F.clients x) :
    A.Uses ((B.incidence P h).needs i) := by
  constructor
  · rw [m.1]
    exact B.disk P h own
  change i ∈ B.rightList A.index
  rw [rightList,m.2]
  exact own

end Roster
end TriAPX
