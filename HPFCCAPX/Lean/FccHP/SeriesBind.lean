module

public import FccHP.SeriesContext

/-! Binding an index in a nested loop preserves outer computations. Rebinding it to a smaller value computes prefix sums. -/
@[expose] public section
namespace FccHP.Series
open Scan NPComplete.CookLevin
open Format (Data)
variable {S T : Type} {b c d k l m n : ℕ}

abbrev Index (f : S → ℕ) := (s : S) × Fin (f s)

def Context.child (C : Context S) (f : S → ℕ) : Context (Index f) :=
  ⟨fun x => C.u x.1, fun x => C.a x.1, C.depth+1,
   fun x => Function.update (C.slots x.1) C.depth x.2.val⟩

variable {C : Context S} {f g : S → ℕ} {F : Index f → ℕ}

theorem outer {x : Index f} {e : Env} (p : (C.child f).ok x e) : C.ok x.1 e := by
  intro j h
  have a := p j (Nat.lt_succ_of_lt h)
  exact a.trans (Function.update_of_ne h.ne _ _)

theorem extend {s : S} {e : Env} (h : C.ok s e) (i : Fin (f s)) :
    (C.child f).ok ⟨s,i⟩ (Function.update e C.depth i.val) := by
  intro j a
  change j < C.depth+1 at a
  by_cases eq : j = C.depth
  · subst j; simp [Context.child]
  simp only [Context.child,Function.update_of_ne eq,h j (by omega)]

theorem Num.lift (p : Num C b g) (f : S → ℕ) :
    Num (C.child f) b (fun x => g x.1) := by
  obtain ⟨z,h,e⟩ := p
  exact ⟨z,h,fun x v l => e _ _ (outer l)⟩

theorem index (C : Context S) (f : S → ℕ) :
    Num (C.child f) 0 (fun x => x.2.val) := by
  refine ⟨.reg C.depth,le_rfl,?_⟩
  intro x e h
  exact (h _ (Nat.lt_succ_self C.depth)).trans (Function.update_self _ _ _)

theorem Num.sum (p : Num C b f) (q : Num (C.child f) c F) :
    Num C (max b c+2) (fun s => ∑ i : Fin (f s), F ⟨s,i⟩) := by
  obtain ⟨x,l,a⟩ := p
  obtain ⟨y,r,w⟩ := q
  refine ⟨.loop C.depth x y,?_,?_⟩
  · rw [Machine.width]; omega
  intro s e h
  rw [Term.eval,a _ _ h]
  apply Finset.sum_congr rfl
  intro i _
  exact w _ _ (extend h i)

def prior (F : Index f → ℕ) (x : Index f) :=
  ∑ i : Fin x.2.val, F ⟨x.1,i.castLE x.2.isLt.le⟩

theorem Num.prior (p : Num (C.child f) c F) :
    Num (C.child f) (c+2) (Series.prior F) := by
  obtain ⟨y,r,w⟩ := p
  refine ⟨.loop C.depth (.reg C.depth) y,?_,?_⟩
  · simp [Machine.width,r]
  intro x e h
  have v : e C.depth = x.2.val :=
    (h _ (Nat.lt_succ_self C.depth)).trans (Function.update_self _ _ _)
  rw [Term.eval,Term.eval,v,Series.prior]
  apply Finset.sum_congr rfl
  intro i _
  exact w _ _ (extend (outer h) (i.castLE x.2.isLt.le))

end FccHP.Series
