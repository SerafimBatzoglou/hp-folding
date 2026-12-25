module

public import SquareFold.Arc

/-! Rotation of the selected ranks, including the unobserved seam. -/
@[expose] public section
namespace SquareFold.Circle

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}

def rot (a i : Fin n) : Fin n :=
  ⟨if a.val+i.val < n then a.val+i.val else a.val+i.val-n,by split <;> omega⟩

theorem turn_rot (a i : Fin n) : turn a (rot a i) = i.val := by
  simp only [turn,rot]
  split_ifs <;> omega

def rotate (a : Fin n) : Fin n ≃ Fin n where
  toFun := rot a
  invFun i := ⟨turn a i,by unfold turn; split <;> omega⟩
  left_inv i := Fin.ext (turn_rot a i)
  right_inv i := by
    apply Fin.ext
    simp only [turn,rot]
    split_ifs <;> omega

theorem next_rot (a i : Fin n) : next (rot a i) = rot a (next i) := by
  apply Fin.ext
  simp only [next,rot]
  split_ifs <;> omega

theorem next_distance (g : Fin n → ℕ) (a i : Fin n) :
    dist g a i + g i = dist g a (next i) + (if next i = a then pre g n else 0) := by
  have step : pre g (i.val+1) = pre g i.val + (g i:ℤ) := by rw [pre,dite_eq_left i.isLt]
  by_cases h : i.val+1 < n
  · have l : (next i).val = i.val+1 := by simp [next,h]
    simp only [dist,Fin.ext_iff,l]
    split_ifs <;> omega
  have l : (next i).val = 0 := by simp [next,h]
  rw [show i.val+1=n by omega] at step
  simp only [dist,Fin.ext_iff,l,pre.eq_1]
  split_ifs <;> omega

theorem pre_rot (g : Fin n → ℕ) (a i : Fin n) :
    pre (g ∘ rot a) i.val = dist g a (rot a i) := by
  obtain ⟨k,h⟩ := i
  induction k with
  | zero =>
    have eq : rot a ⟨0,h⟩ = a := by simp [rot]
    rw [eq,dist_self]; rfl
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have e : next (rot a i) = rot a ⟨k+1,h⟩ := by rw [next_rot]; simp [i,next,h]
    have ne : rot a ⟨k+1,h⟩ ≠ a := by
      intro bad
      have q := turn_rot a ⟨k+1,h⟩
      rw [bad] at q
      simp [turn] at q
    have q := next_distance g a (rot a i)
    rw [e,ite_eq_right ne,add_zero] at q
    rw [pre,dite_eq_left i.isLt,ih i.isLt]
    exact q

theorem total_rot (g : Fin n → ℕ) (a : Fin n) : pre (g ∘ rot a) n = pre g n := by
  have := a.isLt
  let i : Fin n := ⟨n-1,by omega⟩
  have l : i.val+1=n := by dsimp [i]; omega
  have e : next (rot a i) = a := by rw [next_rot]; simp [next,l,rot]
  have q := next_distance g a (rot a i)
  rw [e,dist_self,ite_eq_left rfl,zero_add] at q
  have b : pre (g ∘ rot a) (i.val+1) = pre g n := by
    rw [pre,dite_eq_left i.isLt,pre_rot]
    exact q
  rwa [l] at b

theorem dist_rot (g : Fin n → ℕ) (a i k : Fin n) :
    dist (g ∘ rot a) i k = dist g (rot a i) (rot a k) := by
  rw [dist,pre_rot,pre_rot,total_rot]
  rcases lt_trichotomy i k with l|rfl|l
  · rw [ite_eq_left (show i.val ≤ k.val from l.le)]
    exact order_turn g _ _ _ (by rw [turn_rot,turn_rot]; exact l)
  · rw [ite_eq_left le_rfl,sub_self,dist_self]
  rw [ite_eq_right (show ¬i.val ≤ k.val from not_le.mpr l)]
  have ne : rot a k ≠ rot a i := fun h => l.ne ((rotate a).injective h)
  have e := dist_compl g ne
  have d := order_turn g a (rot a k) (rot a i) (by rw [turn_rot,turn_rot]; exact l)
  omega

theorem rot_count (a : Fin n) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i => p (rot a i)).card = (Finset.univ.filter p).card :=
  Finset.card_equiv (rotate a) (fun i => by simp [rotate])

theorem units_rot (g : Fin n → ℕ) (a : Fin n) : units (g ∘ rot a) = units g :=
  rot_count a (fun i => g i = 1)

theorem valid_rot (v : valid m j c g) (a : Fin n) :
    valid m j (c ∘ rot a) (g ∘ rot a) := by
  refine ⟨v.1,(rot_count a (fun i => c i = true)).trans v.2.1,
    fun i => v.2.2.1 _,?_,by rw [units_rot]; exact v.2.2.2.2⟩
  intro i
  simp only [Function.comp_apply,← next_rot]
  exact v.2.2.2.1 _

end SquareFold.Circle
