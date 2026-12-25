module

public import CubicHP.Trace

/-! A straight rail spelling any binary word. The same function
    describes both the sites of a stack and the unswitched walks. -/
@[expose] public section
namespace CubicHP.Build

def bar (x : ℤ) (a : Rail) : Word → Piece
  | [] => []
  | l::ls => (l,x,a)::bar (x+1) a ls

theorem bar_append (x : ℤ) (a : Rail) (w v : Word) :
    bar x a (w ++ v) = bar x a w ++ bar (x+w.length) a v := by
  induction w generalizing x with
  | nil => simp [bar]
  | cons l w ih =>
    rw [List.cons_append,bar,bar,List.cons_append,ih,List.length_cons]
    rw [show x+1+(w.length : ℤ) = x+↑(w.length+1) by omega]

theorem bar_trace (x : ℤ) (a : Rail) {w : Word} (pos : 0 < w.length) :
    Trace (bar x a w) w (x,a) (x+w.length-1,a) := by
  induction w generalizing x with
  | nil => contradiction
  | cons l w ih =>
    have one : Trace [(l,x,a)] [l] (x,a) (x,a) := ⟨rfl,rfl,rfl,by simp⟩
    cases w with
    | nil => simpa only [bar,List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,
        Nat.cast_succ,zero_add,add_sub_cancel_right] using one
    | cons k t =>
      have rest := ih (x+1) (by simp)
      exact (one.append rest (ahead x a)).change rfl rfl
        (Prod.ext (by simp only [List.length_cons]; omega) rfl)

theorem bar_member {x : ℤ} {a : Rail} {l : Letter} {y : ℤ} {b : Rail} {w : Word}
    (h : (l,y,b) ∈ bar x a w) : b = a ∧ x ≤ y ∧ y < x+w.length := by
  induction w generalizing x with
  | nil => contradiction
  | cons k w ih =>
    rw [bar,List.mem_cons] at h
    rw [List.length_cons]
    rcases h with eq|mem
    · obtain ⟨_,rfl,rfl⟩ := (show l = k ∧ y = x ∧ b = a by simpa using eq)
      exact ⟨rfl,by omega,by omega⟩
    · obtain ⟨eq,lo,hi⟩ := ih mem
      exact ⟨eq,by omega,by omega⟩

theorem bar_unique (x : ℤ) (a : Rail) (w : Word) : ((bar x a w).map Prod.snd).Nodup := by
  induction w generalizing x with
  | nil => simp [bar]
  | cons l w ih =>
    rw [bar,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro bad
    obtain ⟨⟨k,y,b⟩,m,eq⟩ := List.mem_map.mp bad
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have := (bar_member m).2.1
    omega

end CubicHP.Build
