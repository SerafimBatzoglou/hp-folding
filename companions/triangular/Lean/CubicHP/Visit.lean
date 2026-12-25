module

public import CubicHP.Persistence

/-! Locate an arbitrary supply triple, including at a hit boundary.
    The middle visit is exactly the range between the two ones. -/
@[expose] public section
namespace CubicHP
open Spell

variable {ds l r u v : List ℕ} {B i j : ℕ}

theorem passes_length (l : List ℕ) : (passes l).length = 3*l.length+2 := by
  simp [passes]
  omega

/-- i counts the gates strictly before this level. The three passes
    divide the levels into three equal consecutive groups. -/
structure Visit (B : ℕ) (ds : List ℕ) (i : ℕ) (u l v : List ℕ) : Prop where
  full : ds = u ++ passes l ++ v
  plain : Plain l
  short : l.length < B
  even : span u % 2 = 0
  start : EndTwo u
  stop : StartTwo v
  lower : u.length ≤ i
  upper : i ≤ u.length + (passes l).length

theorem Intervals.visit (h : Intervals B ds) (m : i ≤ ds.length) :
    ∃ u l v, Visit B ds i u l v := by
  induction h generalizing i with
  | @last l p len =>
    exact ⟨[],l,[],by simp,p,len,rfl,.inl rfl,.inl rfl,Nat.zero_le _,by simpa⟩
  | @more l r p len _ ih =>
    by_cases le : i ≤ (passes l).length
    · exact ⟨[],l,2::r,rfl,p,len,rfl,.inl rfl,.inr ⟨_,rfl⟩,Nat.zero_le _,by simpa⟩
    rw [List.length_append,List.length_cons] at m
    obtain ⟨u,t,v,hit⟩ := ih (i := i - ((passes l).length+1)) (by omega)
    refine ⟨passes l ++ 2::u,t,v,?_,hit.plain,hit.short,?_,?_,hit.stop,?_,?_⟩
    · simp [hit.full]
    · rw [span_append,show span (2::u) = 16+span u by rfl]
      have := p.triple_even
      have := hit.even
      omega
    · right
      rcases hit.start with rfl|⟨x,rfl⟩
      · exact ⟨passes l,rfl⟩
      · exact ⟨passes l ++ 2::x,by simp⟩
    · have := hit.lower
      rw [List.length_append,List.length_cons]
      omega
    · have := hit.upper
      rw [List.length_append,List.length_cons]
      omega

theorem Plain.take (h : Plain l) (i : ℕ) : Plain (l.take i) :=
  fun q hq => h q (List.mem_of_mem_take hq)

theorem take_past {α : Type} {l r : List α} (h : l.length ≤ i) :
    (l++r).take i = l ++ r.take (i-l.length) := by
  rw [List.take_append,List.take_of_length_le h]

theorem pass_parity (p : Plain l) (i : ℕ) :
    span ((passes l).take i) % 2 = 1 ↔ l.length < i ∧ i ≤ 2*l.length+1 := by
  have e : passes l = l ++ 1::(l.reverse ++ 1::l) := by simp [passes]
  rw [e]
  by_cases a : i ≤ l.length
  · rw [List.take_append_of_le_length a,(p.take _).even]
    omega
  rw [take_past (by omega),show i-l.length = i-l.length-1+1 by omega,
    List.take_succ_cons,span_append]
  have pe := p.even
  have c (x : List ℕ) : span (1::x) = 11+span x := rfl
  rw [c]
  by_cases b : i-l.length-1 ≤ l.reverse.length
  · rw [List.take_append_of_le_length b]
    have := (p.rev.take (i-l.length-1)).even
    rw [List.length_reverse] at b
    omega
  rw [take_past (by omega),List.length_reverse,span_append]
  rw [List.length_reverse] at b
  rw [show i-l.length-1-l.length = i-l.length-1-l.length-1+1 by omega,List.take_succ_cons,c]
  have := (p.take (i-l.length-1-l.length-1)).even
  have := p.rev.even
  omega

theorem Visit.parity (h : Visit B ds i u l v) :
    span (ds.take i) % 2 = 1 ↔
      u.length + l.length < i ∧ i ≤ u.length + 2*l.length + 1 := by
  have ub := h.upper
  rw [h.full,List.take_append_of_le_length (by rw [List.length_append]; exact ub),
    take_past h.lower,span_append]
  have e := h.even
  have p := pass_parity h.plain (i-u.length)
  omega

end CubicHP
