module

public import FccHP.TorusNumber
public import Mathlib.GroupTheory.Perm.List

/-! Three ordered literal slots per clause. Occurrences of one
variable are cycled in their input order, including repeated slots. -/
@[expose] public section
namespace FccHP.Clause
abbrev Occ (l : ℕ) := Fin l × Fin 3

structure Formula (v l : ℕ) where
  name : Occ l → Fin v
  sign : Occ l → Bool

variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

def Good (F : Formula v l) (a : Fin v → Bool) (k : Fin l) :=
  ∃ d : Fin 3, a (F.name (k,d)) = F.sign (k,d)

instance goodDec (F : Formula v l) (a : Fin v → Bool) (k : Fin l) :
    Decidable (Good F a k) := by unfold Good; infer_instance

def failures (F : Formula v l) (a : Fin v → Bool) :=
  Finset.univ.filter (fun k => ¬ Good F a k)

def Satisfiable (F : Formula v l) := ∃ a, ∀ k, Good F a k

def fiber (F : Formula v l) (i : Fin v) := Finset.univ.filter (fun x => F.name x = i)

def Bounded (F : Formula v l) (B : ℕ) := ∀ i, (fiber F i).card ≤ B

def positions (l : ℕ) : Fin (l*3) ≃ Occ l := finProdFinEquiv.symm

def rows (F : Formula v l) (i : Fin v) :=
  (List.ofFn (positions l)).filter (fun x => decide (F.name x = i))

theorem rows_mem {i : Fin v} : x ∈ rows F i ↔ F.name x = i := by
  rw [rows,List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
  exact and_iff_right ((positions l).surjective x)

theorem rows_nodup (F : Formula v l) (i : Fin v) : (rows F i).Nodup :=
  (List.nodup_ofFn_ofInjective (positions l).injective).filter _

def after (F : Formula v l) (x : Occ l) := (rows F (F.name x)).formPerm x

@[simp] theorem after_name (F : Formula v l) (x : Occ l) : F.name (after F x) = F.name x :=
  rows_mem.mp (List.formPerm_apply_mem_of_mem (rows_mem.mpr rfl))

theorem after_injective (F : Formula v l) : Function.Injective (after F) := by
  intro x y h
  have e : F.name x = F.name y := by rw [← after_name F x,h,after_name]
  unfold after at h
  rw [e] at h
  exact Equiv.injective _ h

theorem cycle {P : Occ l → Prop} (eq : F.name y = F.name x) (p : P x)
    (step : ∀ z, F.name z = F.name x → P z → P (after F z)) : P y := by
  let R := rows F (F.name x)
  have all (n : ℕ) : (R.formPerm ^ n) x ∈ R ∧ P ((R.formPerm ^ n) x) := by
    induction n with
    | zero => exact ⟨rows_mem.mpr rfl,p⟩
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      refine ⟨List.formPerm_apply_mem_of_mem ih.1,?_⟩
      have h := step _ (rows_mem.mp ih.1) ih.2
      unfold after at h
      rwa [rows_mem.mp ih.1] at h
  obtain ⟨i,hi,hx⟩ := List.getElem_of_mem (show x ∈ R from rows_mem.mpr rfl)
  obtain ⟨j,hj,hy⟩ := List.getElem_of_mem (show y ∈ R from rows_mem.mpr eq)
  have u := (all (R.length+j-i)).2
  rw [← hx,List.formPerm_pow_apply_getElem R (rows_nodup _ _)] at u
  have e : (i+(R.length+j-i)) % R.length = j := by
    rw [show i+(R.length+j-i) = R.length+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hj]
  simpa only [e,hy] using u

end FccHP.Clause
