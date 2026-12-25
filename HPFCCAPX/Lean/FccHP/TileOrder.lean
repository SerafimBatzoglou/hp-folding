module

public import FccHP.EdgeOrder
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sum

/-! Extend the matching to permutations of AB and BC. The extra
indices are exactly the graph strands to put on private lines. -/
@[expose] public section
namespace FccHP.Stack
variable {g : ℕ} {V : Type} {G : Tripartite V g} {c : Selection g}
  {L R : Equiv.Perm (Fin g)} {i : Fin g} {a : Fin 3}

def Aligned (G : Tripartite V g) (c : Selection g) (L R : Equiv.Perm (Fin g)) :=
  ∀ i, (c i).isSome → G.Forms i (L i) (R i)

theorem align_order (h : G.Packing c) : ∃ L R, Aligned G c L R := by
  let A := {i : Fin g // (c i).isSome}
  let f : A → Fin g := Subtype.val
  let pair (i : A) := (c i.val).get i.property
  have ok (i : A) : c i.val = some ((pair i).1,(pair i).2) := (Option.some_get i.property).symm
  have inj (x y : A) (ne : x ≠ y) : (pair x).1 ≠ (pair y).1 ∧ (pair x).2 ≠ (pair y).2 :=
    h.separate x.val y.val (fun e => ne (Subtype.ext e)) _ _ _ _ (ok x) (ok y)
  obtain ⟨L,left⟩ := Equiv.Perm.exists_extending_pair f (fun i => (pair i).1)
    Subtype.val_injective (fun x y e => Classical.byContradiction fun ne => (inj x y ne).1 e)
  obtain ⟨R,right⟩ := Equiv.Perm.exists_extending_pair f (fun i => (pair i).2)
    Subtype.val_injective (fun x y e => Classical.byContradiction fun ne => (inj x y ne).2 e)
  refine ⟨L,R,?_⟩
  intro i m
  let x : A := ⟨i,m⟩
  change G.Forms i (L (f x)) (R (f x))
  rw [left,right]
  exact h.forms _ _ _ (ok x)

abbrev Slot := Fin 3 ⊕ Fin 7
abbrev Place (g : ℕ) := Fin g × Slot

def graphID (L R : Equiv.Perm (Fin g)) (i : Fin g) (a : Fin 3) : Fin (10*g) :=
  if a = 0 then ⟨(L i).val,by omega⟩ else if a = 1 then ⟨2*g+i.val,by omega⟩
  else ⟨g+(R i).val,by omega⟩

def idleID (i : Fin g) (b : Fin 7) : Fin (10*g) := ⟨3*g+7*i.val+b.val,by omega⟩

def address (L R : Equiv.Perm (Fin g)) (t : Place g) : Fin (10*g) :=
  Sum.elim (graphID L R t.1) (idleID t.1) t.2

theorem graph_inj {j : Fin g} {a' : Fin 3}
    (e : graphID L R i a = graphID L R j a') : i = j ∧ a = a' := by
  have l : L i = L j → i = j := fun h => L.injective h
  have r : R i = R j → i = j := fun h => R.injective h
  unfold graphID at e
  split_ifs at e <;> simp only [Fin.ext_iff] at * <;> omega

theorem permute (L R : Equiv.Perm (Fin g)) : Function.Bijective (address L R) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Place,Slot]; omega⟩
  rintro ⟨i,a|b⟩ ⟨j,a'|b'⟩ e
  · obtain ⟨rfl,rfl⟩ := graph_inj (i := i) (a := a) (j := j) (a' := a') (L := L) (R := R) e
    rfl
  · simp only [address,Sum.elim_inl,Sum.elim_inr,graphID,idleID] at e
    split_ifs at e <;> simp only [Fin.mk.injEq] at e <;> omega
  · simp only [address,Sum.elim_inl,Sum.elim_inr,graphID,idleID] at e
    split_ifs at e <;> simp only [Fin.mk.injEq] at e <;> omega
  · change idleID i b = idleID j b' at e
    simp only [idleID,Fin.mk.injEq] at e
    have : i = j := by omega
    have : b = b' := by omega
    simp_all

end FccHP.Stack
