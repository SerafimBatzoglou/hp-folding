module

public import CubicHP.StackInspect

/-! Use an arbitrary finite transition table, charging only the selected branch. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin
variable {U R A : Type} {k : U → R} {x y : U → Tape} {value : U → A} {name : A → Tape}

theorem Fast.table (inj : Function.Injective name)
    (h : Fast k x (fun u => name (value u))) (l : List A) (cover : ∀ u, value u ∈ l)
    (piece : ∀ a, Fast (fun u : {v // value v = a} => k u.val)
      (fun u => x u.val) (fun u => y u.val)) :
    Fast k x y := by
  induction l generalizing U with
  | nil => exact (Fast.const k x []).congr fun u => False.elim (List.not_mem_nil (cover u))
  | cons a l ih =>
    have e (u : U) : decide (name (value u) = name a) = true ↔ value u = a := by
      rw [decide_eq_true_eq,inj.eq_iff]
    apply (h.equals (name a)).branch
    · exact (piece a).pull (fun v : {u // decide (name (value u) = name a) = true} => ⟨v.val, (e _).mp v.property⟩)
    · let W := {u // decide (name (value u) = name a) = false}
      apply ih (value := fun u : W => value u.val) (h.pull Subtype.val)
      · intro u
        exact (List.mem_cons.mp (cover u.val)).resolve_left fun he =>
          Bool.false_ne_true (u.property.symm.trans ((e _).mpr he))
      · intro b
        exact (piece b).pull fun u : {w : W // value w.val = b} => ⟨u.val.val,u.property⟩

theorem Fast.casesOf [Fintype A] (inj : Function.Injective name)
    (h : Fast k x (fun u => name (value u)))
    (piece : ∀ a, Fast (fun u : {v // value v = a} => k u.val)
      (fun u => x u.val) (fun u => y u.val)) :
    Fast k x y :=
  h.table inj Finset.univ.toList (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)) piece

noncomputable def label [Fintype A] (a : A) : Tape :=
  List.replicate ((Fintype.equivFin A) a).val true

theorem label_inj [Fintype A] : Function.Injective (label (A := A)) := by
  intro a b h
  have e := congrArg List.length h
  simp only [label,List.length_replicate] at e
  exact (Fintype.equivFin A).injective (Fin.ext e)

theorem label_size [Fintype A] (a : A) : (label a).length ≤ Fintype.card A := by
  rw [label,List.length_replicate]
  exact Nat.le_of_lt (Fin.isLt _)

end CubicHP.Machine.Stack
