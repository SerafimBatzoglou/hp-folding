module

public import HP3D.StripSpacing

/-! Delete some zeros in each long run. Keep the group discount exact by preserving the first flag of every shortened suffix used in the recursion. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense
open Train

def basic : Flags → ℤ
  | [] => 0
  | false::w => 920 + basic w
  | true::w => Train.charge .plain true w + basic w

theorem basic_zeros (n : ℕ) (w : Flags) : basic (zeros n++w)=920*n+basic w := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    rw [zeros_succ,List.cons_append,basic,ih,Nat.cast_succ]; ring

theorem bill_zeros (n : ℕ) (w : Flags) (h : lead w=1) :
    bill .plain (zeros n++w)=920*n+stripGain (n+1)+bill .plain w := by
  induction n with
  | zero => simp [zeros,stripGain]
  | succ n ih =>
    rw [zeros_succ,List.cons_append,bill,Train.charge,lead_zeros,h,add_comm 1 n,ih,Nat.cast_succ]
    simp only [Kind.base,Kind.bonus]
    push_cast
    ring

structure Short (w f : Flags) (v : ℕ) : Prop where
  choose : Flexible f w v
  head : f.head?=w.head?
  size : w.length ≤ f.length ∨ 28 ≤ f.length
  price : bill .plain w ≤ basic f+200*v

variable {w f : Flags} {v : ℕ}

theorem empty : Short [] [] 0 :=
  ⟨.same _,rfl,Or.inl le_rfl,by simp [bill,basic]⟩

theorem Short.one (h : Short w f v) : Short (true::w) (true::f) v := by
  refine ⟨?_,rfl,?_,?_⟩
  · exact (show 0+v=v by omega) ▸ (Flexible.same [true]).join h.choose
  · have := h.size
    simp only [List.length_cons]
    omega
  rw [bill,basic,one_after,one_after,h.head]
  have := h.price
  omega

theorem zero_plan (z : ℕ) : ∃ m v : ℕ, Flexible (zeros m) (zeros z) v ∧
    (m=z ∨ 28 ≤ m) ∧ (z=0 ↔ m=0) ∧ 920*z+stripGain (z+1) ≤ 920*m+200*v := by
  by_cases h : 144 ≤ z
  · obtain ⟨l,p,e,u,t,_⟩ := all_sizes z h
    cases l with
    | nil => contradiction
    | cons i l =>
      let n := size (i::l)+1
      have b : 28 ≤ z-n := by unfold n; omega
      have k := Flexible.stack e b
      rw [show size (i::l)+1+(z-n)=z by unfold n; omega] at k
      refine ⟨z-n,gross (i::l)+1,k,.inr b,by omega,?_⟩
      unfold n; omega
  have x : stripGain (z+1)=0 := by unfold stripGain; omega
  exact ⟨z,0,.same _,.inl rfl,Iff.rfl,by omega⟩

theorem Short.run (h : Short w f v) (g : lead w=1) (z : ℕ) :
    ∃ a u, Short (zeros z++w) a u := by
  obtain ⟨m,x,k,p,q,r⟩ := zero_plan z
  refine ⟨zeros m++f,x+v,k.join h.choose,?_,?_,?_⟩
  · cases z <;> cases m
    · exact h.head
    · omega
    · omega
    · rfl
  · have := h.size
    simp only [List.length_append,length_zeros]
    omega
  rw [bill_zeros z _ g,basic_zeros,Nat.cast_add]
  have := h.price
  omega

theorem shorten (w : Flags) : ∃ f v, Short w f v := by
  suffices ∀ z : ℕ, ∃ f v, Short (zeros z++w) f v from this 0
  induction w with
  | nil => exact fun z => empty.run rfl z
  | cons e w ih =>
    cases e with
    | false =>
      intro z
      simpa only [show zeros (z+1)=zeros z++[false] from zeros_add z 1,
        List.append_assoc,List.singleton_append] using ih (z+1)
    | true =>
      obtain ⟨f,v,h⟩ := ih 0
      exact fun z => h.one.run rfl z

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
