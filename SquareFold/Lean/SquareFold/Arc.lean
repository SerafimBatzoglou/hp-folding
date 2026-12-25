module

public import SquareFold.Distance

/-! From a circular order of colors and positive spacings to tests on
arbitrary arcs. Only neighboring ranks can lose an odd contact to a
unit spacing. -/
@[expose] public section
namespace SquareFold.Circle

variable {m j n : ℕ} {g : Fin n → ℕ} {c : Fin n → Bool}

def turn (i k : Fin n) := if i.val ≤ k.val then k.val-i.val else n+k.val-i.val

theorem pre_ones (a : ℕ) (h : a ≤ n) : pre (fun _ : Fin n => 1) a = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pre,ih (by omega),dite_eq_left (by omega)]
    omega

theorem turn_dist (i k : Fin n) : dist (fun _ : Fin n => 1) i k = turn i k := by
  rw [dist,pre_ones _ i.isLt.le,pre_ones _ k.isLt.le,pre_ones _ le_rfl,turn]
  split <;> omega

theorem order_turn (g : Fin n → ℕ) (a i k : Fin n) (h : turn a i < turn a k) :
    dist g a k - dist g a i = dist g i k := by
  apply ordered_dist (fun _ : Fin n => 1)
  rw [turn_dist,turn_dist]
  omega

theorem pre_inc (p : ∀ i, 0 < g i) (a b : ℕ) (h : a ≤ b) (u : b ≤ n) :
    (b : ℤ)-a ≤ pre g b - pre g a := by
  induction b, h using Nat.le_induction with
  | base => omega
  | succ b _ ih =>
    have hb : b < n := u
    have := p ⟨b,hb⟩
    have step := ih hb.le
    rw [pre,dite_eq_left hb]
    omega

theorem turn_le (p : ∀ i, 0 < g i) (i k : Fin n) : (turn i k : ℤ) ≤ dist g i k := by
  unfold turn dist
  split
  · have := pre_inc p _ _ ‹_› k.isLt.le
    omega
  have l := pre_inc p _ _ i.isLt.le le_rfl
  have b := pre_inc p 0 _ (Nat.zero_le _) k.isLt.le
  rw [pre.eq_1] at b
  omega

theorem dist_pos (p : ∀ i, 0 < g i) {i k : Fin n} (ne : i ≠ k) : 0 < dist g i k := by
  have := turn_le p i k
  unfold turn at this
  split at this <;> omega

theorem arc_inc (p : ∀ i, 0 < g i) {a i k : Fin n} (h : turn a i < turn a k) :
    dist g a i < dist g a k := by
  have q := order_turn g a i k h
  have := dist_pos p (show i ≠ k by intro e; rw [e] at h; omega)
  omega

theorem adjacent_rank (p : ∀ i, 0 < g i) {i k : Fin n} (h : dist g i k = 1) :
    next i = k ∧ g i = 1 := by
  have l := turn_le p i k
  rw [h] at l
  have ne : i ≠ k := by intro e; rw [e,dist_self] at h; omega
  have eq : next i = k := by
    apply Fin.ext
    simp only [turn,next] at l ⊢
    split_ifs at * <;> omega
  refine ⟨eq,?_⟩
  have id : pre g (i.val+1) = pre g i.val + (g i : ℤ) := by
    rw [pre,dite_eq_left i.isLt]
  rw [dist] at h
  split at h
  · rw [show k.val = i.val+1 by unfold turn at l; split at l <;> omega,id] at h
    omega
  · have e : k.val = 0 ∧ i.val+1=n := by unfold turn at l; split at l <;> omega
    rw [e.2] at id
    rw [e.1,pre] at h
    omega

def bit (x : Bool) : ℤ := if x then 1 else 0

theorem bit_add {x y : Bool} {d : ℕ} (h : d%2=0 ↔ x=y) :
    (bit x+d)%2=bit y := by
  cases x <;> cases y <;> simp [bit] at h ⊢ <;> omega

theorem pre_color (v : valid m j c g) (z i : Fin n) (a : z.val=0) :
    (bit (c z) + pre g i.val)%2 = bit (c i) := by
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero =>
    have eq : (⟨0,hk⟩ : Fin n) = z := Fin.ext a.symm
    rw [eq,a,pre]
    unfold bit
    split <;> decide
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have e : next i = ⟨k+1,hk⟩ := by simp [next,i,hk]
    have b := bit_add (v.2.2.2.1 i)
    rw [e] at b
    have t : (bit (c z)+pre g k)%2 = bit (c i) := ih i.isLt
    rw [pre,dite_eq_left i.isLt]
    change (bit (c z)+(pre g k+(g i:ℤ)))%2 = _
    omega

theorem full_even (v : valid m j c g) (z : Fin n) (a : z.val=0) : pre g n % 2 = 0 := by
  let i : Fin n := ⟨n-1,by omega⟩
  have l : i.val+1=n := by dsimp [i]; omega
  have e : next i = z := by apply Fin.ext; simp [next,l,a]
  have b := bit_add (v.2.2.2.1 i)
  rw [e] at b
  have d := pre_color v z i a
  have f : pre g (i.val+1) = pre g i.val + (g i:ℤ) := by rw [pre,dite_eq_left i.isLt]
  rw [l] at f
  omega

theorem arc_parity (v : valid m j c g) (i k : Fin n) :
    dist g i k % 2 = 0 ↔ c i = c k := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have a := pre_color v z i rfl
  have b := pre_color v z k rfl
  have d := full_even v z rfl
  rw [dist]
  unfold bit at a b
  cases u : c i <;> cases w : c k <;> simp only [u,w,Bool.false_eq_true,↓reduceIte] at a b <;>
    split <;> simp <;> omega

end SquareFold.Circle
