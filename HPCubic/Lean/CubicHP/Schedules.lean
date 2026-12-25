module

public import CubicHP.LocalMoves

/-! Consecutive legal actions, measured in sites consumed and markers
returned. A prefix can be followed by another plan at its outgoing phase. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan

abbrev Plan := List Action

def emitted : Plan → ℕ
  | [] => 0
  | x :: xs => x.kept + emitted xs

def value (r : Row) (i : ℕ) : Plan → ℕ
  | [] => 0
  | x :: xs => x.gain r i + value r (i+x.width) xs

def Allowed (r : Row) (i s n : ℕ) : Plan → Prop
  | [] => n = 0
  | x :: xs => x.Legal r i s ∧ x.width ≤ n ∧
    Allowed r (i+x.width) ((s+x.kept)%4) (n-x.width) xs

variable {r : Row} {i s n m : ℕ} {xs ys : Plan}

def straight (n : ℕ) : Plan := List.replicate n .ordinary

theorem straight_ok (r : Row) (i s n : ℕ) : Allowed r i s n (straight n) := by
  induction n generalizing i s with
  | zero => simp [straight,Allowed]
  | succ n ih =>
    simp only [straight,List.replicate_succ,Allowed,Action.Legal,Action.width,Nat.add_sub_cancel]
    exact ⟨trivial,by omega,ih _ _⟩

theorem straight_size (n : ℕ) : emitted (straight n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show straight (n+1) = .ordinary :: straight n by simp [straight,List.replicate_succ],
      emitted,Action.kept,ih,Nat.add_comm]

theorem Allowed.bounds (a : Allowed r i s n xs) :
    emitted xs ≤ n ∧ min 2 n ≤ emitted xs := by
  induction xs generalizing i s n with
  | nil => simp only [Allowed] at a; simp [emitted,a]
  | cons x xs ih =>
    obtain ⟨_,b,t⟩ := a
    have := ih t
    have := x.size
    rw [emitted]
    omega

theorem Allowed.free (a : Allowed r i s n xs) (e : value r i xs = 0) :
    xs = straight n := by
  induction xs generalizing i s n with
  | nil =>
    simp only [Allowed] at a
    simp [a,straight]
  | cons x xs ih =>
    obtain ⟨l,b,t⟩ := a
    rw [value] at e
    have f := ih t (by omega)
    have u := Action.zero l (by omega)
    subst x
    simp only [Action.width] at b f
    rw [f]
    conv => rhs; rw [show n = (n-1)+1 by omega]
    simp [straight,List.replicate_succ]

theorem Allowed.append (a : Allowed r i s n xs)
    (b : Allowed r (i+n) ((s+emitted xs)%4) m ys) (ph : s < 4) :
    Allowed r i s (n+m) (xs ++ ys) ∧
    value r i (xs ++ ys) = value r i xs + value r (i+n) ys := by
  induction xs generalizing i s n with
  | nil =>
    simp only [Allowed] at a
    simp [a,emitted,Nat.mod_eq_of_lt ph] at b
    simp [a,b,value]
  | cons x xs ih =>
    obtain ⟨l,c,t⟩ := a
    rw [emitted] at b
    have f : i+n = (i+x.width)+(n-x.width) := by omega
    have z : (s+(x.kept+emitted xs))%4 = ((s+x.kept)%4+emitted xs)%4 := by omega
    rw [f,z] at b
    obtain ⟨u,v⟩ := ih t b (by omega)
    rw [List.cons_append,Allowed,value,value,f,show n+m-x.width = n-x.width+m by omega,v]
    exact ⟨⟨l,by omega,u⟩,by omega⟩

/-- Primary objective is doubled payment, secondary objective marker count. -/
def Beats (r : Row) (i : ℕ) (xs ys : Plan) :=
  value r i ys < value r i xs ∨
    (value r i ys = value r i xs ∧ emitted ys ≤ emitted xs)

instance (r : Row) (i : ℕ) (xs ys : Plan) : Decidable (Beats r i xs ys) := by
  unfold Beats
  infer_instance

theorem Beats.trans {zs : Plan} (a : Beats r i xs ys) (b : Beats r i ys zs) :
    Beats r i xs zs := by unfold Beats at *; omega

theorem Beats.weaken (a : Beats r i xs ys) : value r i ys ≤ value r i xs := by
  unfold Beats at a
  omega

theorem Beats.cons (x : Action) (a : Beats r (i+x.width) xs ys) :
    Beats r i (x::xs) (x::ys) := by
  unfold Beats at *
  simp only [value,emitted]
  omega

def champion (r : Row) (i : ℕ) (base : Plan) : List Plan → Plan
  | [] => base
  | x :: l =>
    let other := champion r i base l
    if Beats r i x other then x else other

theorem champion_spec (r : Row) (i : ℕ) (base : Plan) (l : List Plan) :
    champion r i base l ∈ base :: l ∧
      ∀ y ∈ base :: l, Beats r i (champion r i base l) y := by
  induction l with
  | nil => simp [champion,Beats]
  | cons x l ih =>
    rw [champion]
    have mem (y : Plan) : y ∈ base :: x :: l ↔ y = x ∨ y ∈ base :: l := by
      simp only [List.mem_cons]
      tauto
    rw [mem]
    split
    · rename_i e
      refine ⟨Or.inl rfl,fun y hy => ?_⟩
      rcases (mem y).mp hy with rfl|t
      · simp [Beats]
      exact e.trans (ih.2 _ t)
    · rename_i e
      refine ⟨Or.inr ih.1,fun y hy => ?_⟩
      rcases (mem y).mp hy with rfl|t
      · unfold Beats at *
        omega
      exact ih.2 _ t

end CubicHP.Ratio.LocalPlan
