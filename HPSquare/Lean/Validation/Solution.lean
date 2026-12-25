import Validation.Spec
import Scope

/-! Transport the checked theorem to a word of bits and unrestricted
    assignments of integer pairs, including the exact solution tape. -/
namespace SquareChallenge
open SquareHP

def idx (s : Bits) : Fin (Binary.word s).length ≃ Fin s.length :=
  finCongr (List.length_map _)

variable {s : Bits} {p : Fin s.length → Point}

def relabel (s : Bits) (p : Fin s.length → Point) := fun i => p (idx s i)

theorem valid (h : legal s p) : Scope.walk (Binary.word s) (relabel s p) :=
  ⟨h.1.comp (idx s).injective,fun i j e => h.2 (idx s i) (idx s j) e⟩

theorem hydrophobic (s : Bits) (i : Fin (Binary.word s).length) :
    (Binary.word s).get i = Letter.H ↔ s.get (idx s i) = 1 := by
  obtain ⟨j,b⟩ := i
  have hj : j < s.length := by simpa [Binary.word] using b
  change (Binary.word s)[j] = Letter.H ↔ s[j] = 1
  simp [Binary.word,ite_eq_left_iff]

theorem same_count (s : Bits) (p : Fin s.length → Point) :
    Scope.contacts (Binary.word s) (relabel s p) = contacts s p := by
  unfold Scope.contacts contacts
  apply Finset.card_equiv (Equiv.prodCongr (idx s) (idx s))
  intro ij
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,
    hydrophobic,Equiv.prodCongr_apply]
  rfl

theorem transfer {r : Request} (h : approximates s p r) :
    Scope.good (Binary.word s) (relabel s p) r.val := by
  intro q a
  let t := fun i => q ((idx s).symm i)
  have ht : legal s t :=
    ⟨a.1.comp (idx s).symm.injective,fun i j e => a.2 ((idx s).symm i) ((idx s).symm j) e⟩
  have rt : relabel s t = q := by funext i; simp only [relabel,t,Equiv.symm_apply_apply]
  have e := same_count s t
  rw [rt] at e
  rw [e,same_count]
  exact h t ht

theorem dir_eq (a b : Point) (h : distance a b = 1) :
    CubicHP.Direction.triple (Binary.embed b - Binary.embed a) = direction a b := by
  simp only [distance] at h
  change (if b.1 - a.1 ≠ 0 then [0,0,if b.1-a.1 = 1 then 0 else 1]
    else if b.2 - a.2 ≠ 0 then [0,1,if b.2-a.2 = 1 then 0 else 1]
    else [1,0,1] : Bits) = direction a b
  unfold direction
  by_cases x : b.1 - a.1 ≠ 0
  · rw [ite_eq_left x,ite_eq_left (show a.1 ≠ b.1 by omega)]
    by_cases z : a.1 < b.1
    · rw [ite_eq_left z,ite_eq_left (show b.1-a.1 = 1 by omega)]
    rw [ite_eq_right z,ite_eq_right (show b.1-a.1 ≠ 1 by omega)]
  rw [ite_eq_right x,ite_eq_right (show ¬ a.1 ≠ b.1 by omega),
    ite_eq_left (show b.2 - a.2 ≠ 0 by omega)]
  by_cases z : a.2 < b.2
  · rw [ite_eq_left z,ite_eq_left (show b.2-a.2 = 1 by omega)]
  rw [ite_eq_right z,ite_eq_right (show b.2-a.2 ≠ 1 by omega)]

theorem step_eq (h : legal s p) :
    Binary.encode (Scope.liftWalk (valid h)) = steps s p := by
  let f := Binary.raise (Scope.liftWalk (valid h))
  have len : (Binary.liftWord (Binary.word s)).length = s.length := by
    rw [Binary.lift_length,Binary.word,List.length_map]
  change (List.ofFn (CubicHP.Direction.delta f)).flatMap CubicHP.Direction.triple = _
  rw [List.flatMap_def,List.map_ofFn,steps]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_ofFn,len]
  intro i a b
  simp only [List.getElem_ofFn,Function.comp_apply]
  have lt : i < s.length - 1 := by simpa only [List.length_ofFn] using b
  exact dir_eq (p ⟨i,by omega⟩) (p ⟨i+1,by omega⟩) (h.2 _ _ rfl)

end SquareChallenge

theorem SquareChallenge.squareHP :
    ∀ U : SquareChallenge.Problem, U.APX → U.reduces := by
  intro U h
  obtain ⟨⟨P,short⟩,test,score,B,pos,seed,time,good⟩ := h
  let T : CubicHP.Machine.Task := ⟨U.domain,U.feasible,U.value,U.maximize⟩
  obtain ⟨F,r,_,generate,convert,for_request⟩ :=
    Scope.explicit T P short test score B pos seed time good
  refine ⟨F.ratio,F.target,F.solution,r,generate,convert,?_⟩
  intro x
  obtain ⟨a,b,c⟩ := for_request x
  refine ⟨a,b,?_⟩
  intro w
  refine ⟨(c w).1,?_⟩
  intro p hp ok
  rw [← SquareChallenge.step_eq hp]
  exact (c w).2 _ (SquareChallenge.valid hp) (SquareChallenge.transfer ok)

#print axioms SquareChallenge.squareHP
