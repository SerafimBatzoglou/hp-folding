module
public import Ratio.Delta

/-! The two long legs contribute repeated directions. Only the turn
depends on parity. This identity is total even for unused table entries. -/
@[expose] public section
namespace Ratio

def ends (xs : List Site) (a b : Site) : Prop :=
  xs.head? = some a ∧ xs.getLast? = some b

theorem zig_ends (a b d : Site) (n : ℕ) : ends (zig a b d n) a b := by
  match n with
  | 0 => exact ⟨rfl,rfl⟩
  | 1 => rw [zig]; split <;> exact ⟨rfl,rfl⟩
  | n+2 =>
    constructor
    · rfl
    · rw [zig,← List.cons_append,List.getLast?_append]
      rfl

theorem zig_base_shift (a b d : Site) (n : ℕ) :
    delta (zig (a+d) (b+d) d (n%2)) = delta (zig a b d (n%2)) := by
  have e : Adj (a+d+d) (b+d) ↔ Adj (a+d) b := by simp [Adj]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h
  · rw [h,zig,zig,delta_pair,delta_pair a b]
    simp [delta]
  · rw [h,zig,zig]
    simp only [e]
    split <;> simp [delta]

theorem zig_steps (a b d : Site) (n : ℕ) :
    delta (zig a b d n) = List.replicate (n/2) d ++
      delta (zig a b d (n%2)) ++ List.replicate (n/2) (-d) := by
  match n with
  | 0 => simp
  | 1 => simp
  | n+2 =>
    have h := zig_ends (a+d) (b+d) d n
    rw [zig,← List.cons_append,delta_snoc (a := b+d) (by
      rw [List.getLast?_cons,h.2]; rfl),delta_push h.1,
      zig_steps (a+d) (b+d) d n,zig_base_shift,
      show (n+2)/2 = n/2+1 by omega,show (n+2)%2 = n%2 by omega]
    rw [List.replicate_succ,List.replicate_succ' (a := -d)]
    simp

theorem route_ends (a b d : Site) (n : ℕ) : ends (route a b d n) a b := by
  cases n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    rw [route]
    split
    · refine ⟨rfl,?_⟩
      rw [List.getLast?_cons,(zig_ends _ _ _ _).2]
      rfl
    split
    · constructor
      · rw [List.head?_append,(zig_ends _ _ _ _).1]; rfl
      · simp
    · exact zig_ends _ _ _ _

theorem route_steps (a b d : Site) (n : ℕ) :
    delta (route a b d (n+1)) =
    if a+d = b then (corner b d - a) :: delta (zig (corner b d) b d n)
    else if b+d = a then delta (zig a (corner a d) d n) ++ [b - corner a d]
    else delta (zig a b d (n+1)) := by
  rw [route]
  split
  · exact delta_push (zig_ends _ _ _ _).1 _
  split
  · exact delta_snoc (zig_ends _ _ _ _).2 _
  · rfl

def Move.steps (m : Move) (n : ℕ) := delta (0::m.sites n)

theorem Move.long_steps (m : Move) (n : ℕ) :
    m.steps (n+2) = m.a :: (delta (route m.a m.b m.d n) ++ [m.q - m.b]) := by
  rw [steps,sites,ps,← List.cons_append,
    delta_snoc (a := m.b) (by rw [List.getLast?_cons,(route_ends _ _ _ _).2]; rfl),
    delta_push (route_ends _ _ _ _).1,sub_zero]
  rfl

end Ratio
