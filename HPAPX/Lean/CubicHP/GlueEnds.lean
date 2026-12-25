module

public import CubicHP.Glue

/-! A local edge has the same global identifier in two gadgets
    exactly when both of its endpoints have the same global names. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

def edge (t : Fin p) (i : Fin 33) : Fin (count p n 27) := number (place S 27 t i)
def corner (t : Fin p) (i : Fin 12) : ℕ := (number (place S 6 t i)).val

theorem edge_key {t u : Fin p} {i j : Fin 33} (e : edge S t i = edge S u j) :
    i = j ∧ (i.val < 27 → t = u) := place_eq S (number.injective e)

theorem corner_key {t u : Fin p} {i j : Fin 12} (e : corner S t i = corner S u j) :
    i = j ∧ (i.val < 6 → t = u) := place_eq S (number.injective (Fin.ext e))

abbrev Table := Fin 33 → Fin 12 × Fin 12

structure Legal (f : Table) : Prop where
  injective : Function.Injective f
  inside : ∀ i : Fin 33, i.val < 27 → privateEnd (f i)
  outside : ∀ a, ∃ b, f (rim a) = (boundary a,boundary b) ∧ part b = part a

theorem legal_ac : Legal ac := by
  refine ⟨fun i j => (edges i j).1,fun i h => (internal i h).1,?_⟩
  exact fun a => ⟨flip a,(on_rim a).2.2,(show ∀ x, part (flip x) = part x by decide) a⟩

theorem legal_ab : Legal ab :=
  ⟨fun i j => (edges i j).2.1,fun i h => (internal i h).2.1,
   fun a => ⟨a,(on_rim a).1,rfl⟩⟩

theorem legal_bc : Legal bc :=
  ⟨fun i j => (edges i j).2.2,fun i h => (internal i h).2.2,
   fun a => ⟨a,(on_rim a).2.1,rfl⟩⟩

def ends (t : Fin p) (f : Table) (i : Fin 33) :=
  (corner S t (f i).1,corner S t (f i).2)

theorem port_iff {t u : Fin p} {a : Fin 6} :
    port S t a = port S u a ↔ S t (part a) = S u (part a) := by simp [port]

theorem outer_iff {t u : Fin p} {a : Fin 6} :
    corner S t (boundary a) = corner S u (boundary a) ↔ S t (part a) = S u (part a) := by
  unfold corner
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  change place S 6 t (outer 6 a) = place S 6 u (outer 6 a) ↔ _
  rw [place_out,place_out,Sum.inr.injEq,port_iff]

theorem rim_iff {t u : Fin p} {a : Fin 6} :
    edge S t (rim a) = edge S u (rim a) ↔ S t (part a) = S u (part a) := by
  change number (place S 27 t (outer 27 a)) = number (place S 27 u (outer 27 a)) ↔ _
  rw [Equiv.apply_eq_iff_eq,place_out,place_out,Sum.inr.injEq,port_iff]

theorem ends_iff {f : Table} (ok : Legal f) {t u : Fin p} {i j : Fin 33} :
    ends S t f i = ends S u f j ↔ edge S t i = edge S u j := by
  have same : ends S t f i = ends S u f i ↔ edge S t i = edge S u i := by
    rcases cases_pos (d := 27) i with ⟨a,rfl⟩|⟨a,rfl⟩
    · have k : (inner a).val < 27 := a.isLt
      constructor
      · intro e
        have l := corner_key S (congrArg Prod.fst e)
        have r := corner_key S (congrArg Prod.snd e)
        rw [(ok.inside _ k).elim l.2 r.2]
      · intro e
        rw [(edge_key S e).2 k]
    · obtain ⟨b,h,d⟩ := ok.outside a
      change ends S t f (rim a) = ends S u f (rim a) ↔ edge S t (rim a) = edge S u (rim a)
      rw [rim_iff,ends,ends,h,Prod.mk.injEq,outer_iff,outer_iff,d,and_self]
  constructor
  · intro e
    have ij := ok.injective (Prod.ext (corner_key S (congrArg Prod.fst e)).1
      (corner_key S (congrArg Prod.snd e)).1)
    subst j
    exact same.mp e
  · intro e
    obtain rfl := (edge_key S e).1
    exact same.mpr e

end CubicHP.Patch
