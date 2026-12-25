module

public import CubicHP.StackMaximumMask

/-! Prove the exact left-to-right search order on products of finite lists. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Slices

open Amplify
variable {A B : Type} {v : Numbering A} {r : Numbering B} {l : List A} {t : List B}

structure Lists (v : Numbering A) (l : List A) : Prop where
  length : l.length = v.n
  get : ∀ a : A, l[(v.idx a).val]? = some a

theorem Lists.fin (n : ℕ) : Lists (Numbering.fin n) (List.finRange n) :=
  ⟨List.length_finRange,fin_at⟩

theorem Lists.pair (a : Lists v l) (b : Lists r t) :
    Lists (v.pair r) (l.product t) := by
  constructor
  · exact (List.length_product l t).trans (congrArg₂ Nat.mul a.length b.length)
  · rintro ⟨x,y⟩
    change (l.flatMap (fun u => t.map (Prod.mk u)))[(r.idx y).val + r.n*(v.idx x).val]? = _
    rw [Nat.add_comm,flat_at (f := fun u => t.map (Prod.mk u))
      (fun _ => by simp only [List.length_map,b.length]) (a.get x) (r.idx y).isLt,
      List.getElem?_map,b.get,Option.map_some]

theorem Lists.atPos (a : Lists v l) (i : ℕ) (h : i < l.length) :
    (v.idx l[i]).val = i := by
  let j : Fin v.n := ⟨i,a.length ▸ h⟩
  have b : l[i]? = some (v.idx.symm j) := by simpa [j] using a.get (v.idx.symm j)
  rw [List.getElem?_eq_getElem h] at b
  rw [Option.some.inj b,Equiv.apply_symm_apply]

theorem Lists.first (a : Lists v l) (p : A → Bool) (e : A) :
    l.find? p = some e ↔ p e = true ∧
      ∀ i : Fin v.n, i.val < (v.idx e).val → p (v.idx.symm i) = false := by
  rw [List.find?_eq_some_iff_getElem]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,h,rfl,prev⟩ j lt
    rw [a.atPos] at lt
    have f := prev j.val lt
    have eq : l[j.val]? = some (v.idx.symm j) := by simpa using a.get (v.idx.symm j)
    rw [List.getElem?_eq_getElem (lt.trans h)] at eq
    simpa only [Option.some.inj eq,Bool.not_eq_true'] using f
  · intro prev
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp (a.get e)
    refine ⟨_,h,eq,fun i hi => ?_⟩
    have z := prev (v.idx l[i]) (by rw [a.atPos]; exact hi)
    simpa only [Equiv.symm_apply_apply,Bool.not_eq_true'] using z

end CubicHP.Machine.Stack.Slices
