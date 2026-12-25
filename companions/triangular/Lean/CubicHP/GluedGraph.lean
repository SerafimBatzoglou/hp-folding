module

public import CubicHP.GlueEnds

/-! Number all private and boundary edges without any quotient
    choices. Each shared element comes with an incident triple. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

structure Covered where
  owner : Fin 3 → Fin n → Fin p
  covers : ∀ h x, S (owner h x) h = x

variable {S} (C : Covered S)
def address : Obj p n 27 → Fin p × Fin 33
  | .inl (t,a) => (t,inner a)
  | .inr (h,x,b) => (C.owner h x,rim (slot h b))

theorem address_ok (e : Obj p n 27) :
    place S 27 (address C e).1 (address C e).2 = e := by
  rcases e with ⟨t,a⟩|⟨h,x,b⟩
  · exact place_in S t a
  · change place S 27 (C.owner h x) (outer 27 (slot h b)) = _
    rw [place_out]
    simp only [port,slot_part,slot_bit,C.covers]

def whereIs (e : Fin (count p n 27)) := address C (number.symm e)

theorem lookup (e : Fin (count p n 27)) :
    edge S (whereIs C e).1 (whereIs C e).2 = e := by
  rw [whereIs,edge,address_ok,Equiv.apply_symm_apply]

include C in
theorem edge_cover (e : Fin (count p n 27)) : ∃ t i, edge S t i = e :=
  ⟨_,_,lookup C e⟩

def pair (f : Table) (e : Fin (count p n 27)) :=
  ends S (whereIs C e).1 f (whereIs C e).2

theorem pair_edge {f : Table} (ok : Legal f) (t : Fin p) (i : Fin 33) :
    pair C f (edge S t i) = ends S t f i := (ends_iff S ok).mpr (lookup C _)

theorem simple {f : Table} (ok : Legal f) : Function.Injective (pair C f) := by
  intro e d h
  have h' := (ends_iff S ok).mp h
  rwa [lookup,lookup] at h'

def graph : Graph (count p n 27) where
  ab := pair C ab
  bc := pair C bc
  ac := pair C ac
  ab_inj := simple C legal_ab
  bc_inj := simple C legal_bc
  ac_inj := simple C legal_ac

end CubicHP.Patch
