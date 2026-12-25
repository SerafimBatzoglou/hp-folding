module

public import CubicHP.Word

/-! H counts and total encoded lengths. -/
@[expose] public section
namespace CubicHP.Spell
open Letter

def hCount (w : Word) := (hs w).card

theorem h_cons (a : Letter) (w : Word) :
    hCount (a::w) = hCount w + if a = H then 1 else 0 := by
  have sub (i : Idx w) : i.succ ∈ (hs w).image Fin.succ ↔ i ∈ hs w := by
    simp only [Finset.mem_image, (Fin.succ_injective _).eq_iff, exists_eq_right]
  have out : 0 ∉ (hs w).image Fin.succ := by simp [Finset.mem_image]
  have eq : hs (a::w) = if a = H then insert 0 ((hs w).image Fin.succ)
                         else (hs w).image Fin.succ := by
    ext i
    cases i using Fin.cases with
    | zero => split <;> simp_all
    | succ i =>
      have h : (a::w).get i.succ = w.get i := rfl
      split <;> simp only [Finset.mem_insert,Fin.succ_ne_zero,false_or,sub,mem_hs,h]
  unfold hCount
  rw [eq]
  split <;> simp only [Finset.card_insert_of_notMem out,Finset.card_image_of_injective _
    (Fin.succ_injective _),Nat.add_zero]

theorem h_pad (n : ℕ) (v : Word) : hCount (List.replicate n P ++ v) = hCount v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,h_cons,ih]

theorem h_dimers (n : ℕ) (v : Word) : hCount (dimers n v) = 2*n + hCount v := by
  induction n with
  | zero => simp [dimers]
  | succ n ih => simp [dimers,h_cons,ih]; omega

def cost (qs : List ℕ) := (qs.map fun q => 3+2*q).sum

theorem h_through (qs : List ℕ) (v : Word) :
    hCount (through qs v) = cost qs + hCount v := by
  induction qs with
  | nil => simp [through,cost]
  | cons q qs ih =>
    simp [through,h_cons,h_dimers,ih,cost]
    omega

def weight (s : Strand) := cost s.gates + 3

theorem h_emit (g m : ℕ) (s : Strand) (ss : List Strand) :
    hCount (emit g m s ss) = weight s + (ss.map weight).sum := by
  have zero : hCount [] = 0 := by simp [hCount,hs]
  induction ss generalizing s with
  | nil => simp [emit,h_through,h_cons,zero,weight]
  | cons t ts ih =>
    simp [emit,h_through,h_cons,h_pad,ih,weight]
    unfold weight
    omega

theorem h_word (g m : ℕ) (ss : List Strand) :
    hCount (word g m ss) = (ss.map weight).sum := by
  cases ss with
  | nil => simp [word,hCount,hs]
  | cons s ss => simp [word,h_emit]

structure Rated (m : ℕ) (s : Strand) : Prop where
  lo : m ≤ s.gates.length
  hi : s.gates.length ≤ 3*m+2
  range : ∀ q ∈ s.gates, q ≤ 4

theorem list_bounds (qs : List ℕ) (h : ∀ q ∈ qs, q ≤ 4) :
    3*qs.length ≤ cost qs ∧ cost qs ≤ 11*qs.length ∧ span qs ≤ 26*qs.length := by
  induction qs with
  | nil => simp [cost,span]
  | cons q qs ih =>
    have a := h q (by simp)
    have b := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [cost,span,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
    omega

theorem Rated.bounds {m : ℕ} {s : Strand} (h : Rated m s) :
    3*(m+1) ≤ weight s ∧ weight s ≤ 33*(m+1) ∧ span s.gates + 5 ≤ 78*(m+1) := by
  have := list_bounds s.gates h.range
  obtain ⟨l,r,_⟩ := h
  unfold weight
  omega

theorem count_bounds (g m : ℕ) (ss : List Strand) (h : ∀ s ∈ ss, Rated m s) :
    ss.length * (3*(m+1)) ≤ hCount (word g m ss) ∧
    hCount (word g m ss) ≤ ss.length * (33*(m+1)) := by
  rw [h_word]
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have := (h s (by simp)).bounds
    have a := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ss.length,Nat.succ_mul ss.length]
    omega

def perStrand (g m : ℕ) := 78*(m+1) + 10000*(g+m+10)+1

theorem length_bound (g m : ℕ) (ss : List Strand) (h : ∀ s ∈ ss, Rated m s) :
    (word g m ss).length ≤ 1 + ss.length * perStrand g m := by
  induction ss with
  | nil => simp [word]
  | cons s ss ih =>
    have a := (h s (by simp)).bounds
    have b := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [word,List.length_cons,Nat.succ_mul]
    cases ss with
    | nil =>
      rw [emit,through_length]
      simp only [List.length_cons,List.length_nil,Nat.zero_mul,perStrand]
      omega
    | cons t ts =>
      rw [word] at b
      rw [emit_length_cons]
      have bd : steps g m s t ≤ 10000*(g+m+10)+1 := by unfold steps; split <;> omega
      unfold perStrand at b ⊢
      omega

end CubicHP.Spell
