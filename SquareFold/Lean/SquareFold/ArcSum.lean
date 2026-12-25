module

public import SquareFold.AlignBudget

/-! Integer weights on successive pairs of a list, with or without
the edge that closes the circuit. -/
@[expose] public section
namespace SquareFold.Alignment
variable {α : Type}

def circuit (c : α → α → ℤ) (L : List α) := (L.zipWith c (L.rotate 1)).sum

def inside (c : α → α → ℤ) : List α → ℤ
  | x::y::R => c x y + inside c (y::R)
  | _ => 0

theorem circuit_rotate (c : α → α → ℤ) {A B : List α} (p : List.IsRotated A B) :
    circuit c A = circuit c B := by
  obtain ⟨k,rfl⟩ := p
  have h := List.zipWith_rotate_distrib c A (A.rotate 1) k (by simp)
  rw [List.rotate_rotate,Nat.add_comm 1,← List.rotate_rotate] at h
  rw [circuit,circuit,← h]
  exact ((List.rotate_perm _ _).sum_eq).symm

theorem closing (c : α → α → ℤ) (x z : α) (R : List α) :
    (List.zipWith c (x::R) (R++[z])).sum =
      inside c (x::R) + c ((x::R).getLast (by simp)) z := by
  induction R generalizing x with
  | nil => simp [inside]
  | cons y R ih =>
    simp only [List.cons_append,List.zipWith_cons_cons,List.sum_cons,ih,inside,
      List.getLast_cons_cons,add_assoc]

theorem circuit_cons (c : α → α → ℤ) (x : α) (R : List α) :
    circuit c (x::R) = inside c (x::R) + c ((x::R).getLast (by simp)) x := by
  rw [circuit,List.rotate_cons_succ,List.rotate_zero]
  exact closing _ _ _ _

theorem circuit_add (c d : α → α → ℤ) (L : List α) :
    circuit (fun x y => c x y + d x y) L = circuit c L + circuit d L := by
  suffices ∀ B : List α,
      (L.zipWith (fun x y => c x y + d x y) B).sum =
      (L.zipWith c B).sum + (L.zipWith d B).sum from this _
  induction L with
  | nil => simp
  | cons x L ih =>
    intro B
    cases B with
    | nil => simp
    | cons y B =>
      simp only [List.zipWith_cons_cons,List.sum_cons,ih]
      omega

theorem circuit_delta (f : α → ℤ) (L : List α) :
    circuit (fun x y => f y - f x) L = 0 := by
  have e (x z : α) (R : List α) :
      (List.zipWith (fun x y => f y - f x) (x::R) (R++[z])).sum = f z - f x := by
    induction R generalizing x with
    | nil => simp
    | cons y R ih =>
      simp only [List.cons_append,List.zipWith_cons_cons,List.sum_cons,ih]
      omega
  cases L with
  | nil => rfl
  | cons x R =>
    rw [circuit,List.rotate_cons_succ,List.rotate_zero,e,sub_self]

theorem inside_pos {c : α → α → ℤ} {L : List α} (h : 0 < inside c L) :
    ∃ U x y V, L = U ++ x::y::V ∧ 0 < c x y := by
  induction L with
  | nil => simp [inside] at h
  | cons x L ih =>
    cases L with
    | nil => simp [inside] at h
    | cons y R =>
      rw [inside] at h
      by_cases p : 0 < c x y
      · exact ⟨[],x,y,R,rfl,p⟩
      obtain ⟨U,a,b,V,e,q⟩ := ih (by omega)
      exact ⟨x::U,a,b,V,congrArg (x :: ·) e,q⟩

theorem cut_first {c : α → α → ℤ} {L : List α} (h : circuit c L ≤ 2) :
    ∃ M, List.IsRotated L M ∧ inside c M ≤ 1 := by
  by_cases s : inside c L ≤ 1
  · exact ⟨L,List.IsRotated.refl _,s⟩
  obtain ⟨U,x,y,V,rfl,hx⟩ := inside_pos (show 0 < inside c L by omega)
  have r : List.IsRotated (U++x::y::V) (y::(V++U++[x])) := by
    simpa only [List.append_assoc,List.nil_append,List.cons_append] using
      (List.isRotated_append (l := U++[x]) (l' := y::V))
  refine ⟨_,r,?_⟩
  rw [circuit_rotate c r,circuit_cons] at h
  simp only [List.getLast_cons (show V++U++[x] ≠ [] by simp),List.getLast_concat] at h
  omega

end SquareFold.Alignment
