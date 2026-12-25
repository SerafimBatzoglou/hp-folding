module

public import HP3D.StripMarked

/-! Every 28-position window contains a usable flag. Selection of the flag to expand can therefore be deferred until the chain has been chosen. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense
open Train

def Spaced (b : Flags) := ∀ i, lead (b.drop i) ≤ 28

def Flexible (f w : Flags) (v : ℕ) :=
  ∀ b : Flags, Spaced b → b.length=f.length → Marked b f w v

variable {a b f t u w : Flags} {n v : ℕ}

@[simp] theorem length_zeros (n : ℕ) : (zeros n).length=n := List.length_replicate

theorem zeros_succ (n : ℕ) : zeros (n+1) = false::zeros n := List.replicate_succ ..

theorem lead_zeros (n : ℕ) (b : Flags) : lead (zeros n++b) = lead b+n := by
  induction n with
  | zero => simp [zeros]
  | succ n ih => rw [zeros_succ,List.cons_append,lead,ih,add_assoc]

theorem lead_append (a b : Flags) : lead a ≤ lead (a++b) := by
  induction a with
  | nil => exact lead_pos b
  | cons e a ih => cases e <;> simp [lead,ih]

theorem Spaced.drop (h : Spaced b) (n : ℕ) : Spaced (b.drop n) := by
  intro i
  rw [List.drop_drop]
  exact h _

theorem Spaced.take (h : Spaced b) (n : ℕ) : Spaced (b.take n) := by
  intro i
  have t := lead_append ((b.take n).drop i) (b.drop n)
  rw [List.drop_take] at t ⊢
  by_cases e : i ≤ n
  · rw [show b.drop n=(b.drop i).drop (n-i) by rw [List.drop_drop,Nat.add_sub_of_le e],
      List.take_append_drop] at t
    exact t.trans (h i)
  simp [show n-i=0 by omega,lead]

theorem Spaced.mark (h : Spaced b) : Spaced (true::b) := by
  intro i
  cases i with
  | zero => simp [lead]
  | succ i => exact h i

theorem Spaced.extend (h : Spaced b) (e : lead b=1) (k : n ≤ 27) :
    Spaced (zeros n++b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    cases i with
    | zero => rw [List.drop_zero,lead_zeros,e]; omega
    | succ i =>
      rw [zeros_succ,List.cons_append,List.drop_succ_cons]
      exact ih (by omega) i

theorem Spaced.exists_mark (h : Spaced b) (k : 28 ≤ b.length) : true ∈ b := by
  by_contra z
  have e : b=zeros b.length := List.eq_replicate_iff.mpr ⟨rfl,by
    intro i m
    cases i
    · rfl
    exact (z m).elim⟩
  have t := h 0
  rw [List.drop_zero,e,← List.append_nil (zeros b.length),lead_zeros,lead] at t
  omega

theorem Flexible.same (f : Flags) : Flexible f f 0 := fun _ _ h => Marked.same h

theorem Flexible.join (p : Flexible f w v) (q : Flexible t u n) :
    Flexible (f++t) (w++u) (v+n) := by
  intro r h d
  rw [List.length_append] at d
  have a := p (r.take f.length) (h.take _) (by rw [List.length_take]; omega)
  have e := q (r.drop f.length) (h.drop _) (by rw [List.length_drop]; omega)
  simpa only [List.take_append_drop] using a.join e

theorem Flexible.stack {i : ℕ} {l : List ℕ} {m : ℕ}
    (h : (i::l).length%2=0) (e : 28 ≤ m) :
    Flexible (zeros m) (zeros (size (i::l)+1+m)) (gross (i::l)+1) := by
  intro b g x
  rw [length_zeros] at x
  obtain ⟨u,t,rfl⟩ := List.mem_iff_append.mp (g.exists_mark (by omega))
  rw [List.length_append,List.length_cons] at x
  have a := Marked.same (length_zeros u.length).symm
  have k := Marked.take h (Marked.same (length_zeros t.length).symm)
  have p := a.join k
  rw [Nat.add_zero,Nat.zero_add,← zeros_succ,← List.append_assoc,← zeros_add,
    ← zeros_add,← zeros_add] at p
  rwa [show m=u.length+(t.length+1) by omega,show size (i::l)+1+(u.length+(t.length+1))=
    u.length+(size (i::l)+1)+(t.length+1) by omega]

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
