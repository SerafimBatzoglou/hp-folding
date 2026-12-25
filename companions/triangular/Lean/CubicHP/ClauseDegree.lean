module

public import CubicHP.ClauseSlots

/-! Each alternative occurs in a variable choice, at most one
    special triple and two filler triples. Hence degree at most six. -/
@[expose] public section
namespace CubicHP.Clause
open Token
variable {l m : ℕ} {F : Formula l m} {C : Cycle F} {M : Finset (Fin (triples l))}

def altTag : Token l → Fin 6
  | choice _ _ => 0
  | special _ => 1
  | spare _ _ j => ⟨j.val+2,by omega⟩

theorem third_unique {t u : Token l} (eq : third F t = third F u)
    (same : altTag t = altTag u) : t = u := by
  have key := congrArg Fin.val same
  cases t <;> cases u <;>
    simp only [altTag,Fin.val_zero,Fin.val_one] at key <;> try omega
  · have e := Prod.mk.inj eq
    have a := congrArg neg e.2
    rw [involutive,involutive] at a
    rw [e.1,a]
  · rw [(Prod.mk.inj eq).1]
  · have e := Prod.mk.inj eq
    rw [e.1,e.2,Fin.ext (Nat.add_right_cancel key)]

def index (h : Fin 3) (t : Fin (triples l)) :=
  if h = 2 then altTag (serial.symm t) else rowTag (serial.symm t)

theorem tag_inj {a b : Fin (triples l)} (h : Fin 3) (eq : system C a h = system C b h)
    (same : index h a = index h b) : a = b := by
  obtain ⟨t,rfl⟩ := serial.surjective a
  obtain ⟨u,rfl⟩ := serial.surjective b
  apply serial.injective.eq_iff.mpr
  rcases three_cases h with rfl|rfl|rfl
  · rw [first_eq,first_eq] at eq
    exact first_unique (rows.injective eq) (by simpa [index] using same)
  · rw [second_eq,second_eq] at eq
    exact second_unique (rows.injective eq) (by simpa [index] using same)
  · rw [third_eq,third_eq] at eq
    exact third_unique (alts.injective eq) (by simpa [index] using same)

theorem degree (C : Cycle F) : Patch.Bounded (system C) := by
  intro h x
  refine (Finset.card_le_card_of_injOn (index h) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by rw [Finset.card_univ,Fintype.card_fin])
  intro a ma b mb e
  exact tag_inj h ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm) e

end CubicHP.Clause
