module

public import Ratio.Target
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Abel

/-! The output fixes the entire chain up to translation, including all contacts. -/
@[expose] public section
namespace Ratio

theorem encode_unique {a b : List Site} (ha : ∀ d ∈ a, d ∈ dirs) (hb : ∀ d ∈ b, d ∈ dirs)
    (h : a.flatMap encode = b.flatMap encode) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons e b => simp [encode] at h
  | cons d a ih =>
    cases b with
    | nil => simp [encode] at h
    | cons e b =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨h₁,h₂⟩ := List.append_inj h (show (encode d).length = (encode e).length from rfl)
      have de := encode_inj (ha d (by simp)) (hb e (by simp)) h₁
      exact congrArg₂ List.cons de (ih (fun x m => ha x (by simp [m]))
        (fun x m => hb x (by simp [m])) h₂)

variable {w : Word} {f g : Fold w}

theorem output_moves (h : output f = output g) : moves f = moves g :=
  encode_unique (moves_mem f) (moves_mem g) h

theorem output_relative (h : output f = output g) (i : Idx w) :
    f.pos i - f.pos ⟨0,Nat.zero_lt_of_lt i.isLt⟩ =
    g.pos i - g.pos ⟨0,Nat.zero_lt_of_lt i.isLt⟩ := by
  have same := List.ofFn_injective (output_moves h)
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero => simp
  | succ k ih =>
    have step := congrFun same ⟨k, by omega⟩
    have prev := ih (by omega)
    calc
      _ = f.pos ⟨k+1,hk⟩ - f.pos ⟨k,by omega⟩ +
          (f.pos ⟨k,by omega⟩ - f.pos ⟨0,by omega⟩) := by abel
      _ = g.pos ⟨k+1,hk⟩ - g.pos ⟨k,by omega⟩ +
          (g.pos ⟨k,by omega⟩ - g.pos ⟨0,by omega⟩) := congrArg₂ (· + ·) step prev
      _ = _ := by abel

theorem output_delta (h : output f = output g) (i j : Idx w) :
    f.pos j - f.pos i = g.pos j - g.pos i := by
  have e := congrArg₂ (· - ·) (output_relative h j) (output_relative h i)
  simpa only [sub_sub_sub_cancel_right] using e

theorem output_score (h : output f = output g) : f.score = g.score := by
  unfold Fold.score
  congr 1
  ext ⟨i,j⟩
  simp only [Fold.mem_contacts, Adj, output_delta h]

end Ratio
