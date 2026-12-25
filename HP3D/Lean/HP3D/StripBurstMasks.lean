module

public import HP3D.StripBurstStep

/-! Compress the permitted interior words into an exact mask table. A fixed suffix of zeros may be dropped if it is checked at use. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst

def code : Flags → ℕ
  | [] => 0
  | b::u => (if b then 2^u.length else 0) + code u

theorem code_lt (u : Flags) : code u < 2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [code,List.length_cons,pow_succ]
    split <;> omega

def words : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n+1,d =>
    let t := words n (d/4096)
    (if permits (d%4096) [false] then t else []) ++
      if permits (d%4096) [true] then t.map (2^n + ·) else []

theorem words_lt {n d m : ℕ} (a : m ∈ words n d) : m < 2^n := by
  induction n generalizing m d with
  | zero => simp [words] at a; omega
  | succ n ih =>
    rw [pow_succ]
    simp only [words,List.mem_append,List.mem_ite_nil_right,List.mem_map] at a
    rcases a with ⟨_,t⟩|⟨_,v,h,rfl⟩
    · have := ih t; omega
    have := ih h; omega

theorem words_sound {u : Flags} {d : ℕ} (a : code u ∈ words u.length d) :
    Six.allows d u := by
  induction u generalizing d with
  | nil => rfl
  | cons b u ih =>
    have l := code_lt u
    simp only [code,List.length_cons,words,List.mem_append,List.mem_ite_nil_right,
      List.mem_map] at a
    rw [Six.allows,Bool.and_eq_true]
    rcases a with ⟨g,t⟩|⟨g,v,h,e⟩
    · have := words_lt t
      cases b
      · exact ⟨g,ih (by simpa using t)⟩
      simp only [↓reduceIte] at this
      omega
    cases b
    · simp at e; omega
    simp at e
    subst v
    exact ⟨g,ih h⟩

def pack (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::t => (if m%2^s=0 then bit (m/2^s) else 0) ||| pack s t

theorem packed {s m : ℕ} {l : List ℕ} (h : (pack s l).testBit m) :
    m*2^s ∈ l := by
  induction l with
  | nil => simp [pack] at h
  | cons a l ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i e
        simp only [bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        have u := Nat.mod_add_div a (2^s)
        rw [e,zero_add,mul_comm] at u
        subst m
        exact List.mem_cons.mpr (.inl u)
      simp at h
    exact List.mem_cons_of_mem _ (ih h)

def masks (i s : ℕ) :=
  pack s ((table i).flatMap (words (entry i).count))

theorem masks_ok {i s : ℕ} {u : Flags} (k : u.length=(entry i).count)
    (z : code u % 2^s=0) (a : (masks i s).testBit (code u/2^s)) :
    available i u 0 := by
  have h := packed a
  have e := Nat.div_add_mod (code u) (2^s)
  rw [z,add_zero] at e
  rw [mul_comm,e] at h
  obtain ⟨d,p,q⟩ := List.mem_flatMap.mp h
  rw [← k] at q
  exact ⟨d,p,k ▸ Six.quoted (words_sound q)⟩

end Burst

end Detour.Library
end HP3D.Profile.Runs.Strip
