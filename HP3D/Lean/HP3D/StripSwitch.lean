module

public import HP3D.StripTerms

/-! Prove all typed variants suffice for an unrestricted pattern. Each selected digit keeps its payment fields and permits the length actually needed on the original chain. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def choices (d : ℕ) := if d%8=6 then [d-2,d-4] else [d]

def variants : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n+1, d => (variants n (d/4096)).flatMap fun t =>
      (choices (d%4096)).map (fun a => a+4096*t)

inductive Request : ℕ → ℕ → Gaps → ℕ → Prop
  | nil {d : ℕ} : Request 0 d [] 0
  | cons {n d u v : ℕ} {a b : Gaps} (h : Claim (d%4096) a u)
      (g : Request n (d/4096) b v) : Request (n+1) d (a++b) (u+v)

variable {n d s u t : ℕ} {w : Gaps}

theorem choose_support (h : supports d s = true) :
    ∃ e ∈ choices d, supports e s = true ∧ e/8=d/8 := by
  unfold choices
  split
  next a =>
    by_cases v : s=2
    · refine ⟨d-4,by simp,?_,by omega⟩
      rw [supports,ite_eq_right (by omega),ite_eq_left v,
        Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      omega
    have f : s≠1 := by
      intro i
      rw [supports,ite_eq_left i,Nat.testBit_zero,decide_eq_true_eq] at h
      omega
    refine ⟨d-2,by simp,?_,by omega⟩
    rw [supports,ite_eq_right f,ite_eq_right v,
      Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    omega
  exact ⟨d,by simp,h,rfl⟩

theorem ask_same (e : t/8=d/8) (b : Bool) (n : ℕ) : ask t b n = ask d b n := by
  unfold ask
  split_ifs <;> omega

theorem Claim.select (h : Claim d w u) : ∃ e ∈ choices d, Claim e w u := by
  cases h with
  | basic p g r =>
    obtain ⟨e,a,b,_⟩ := choose_support g
    exact ⟨e,a,.basic p b r⟩
  | front g r =>
    obtain ⟨e,a,b,k⟩ := choose_support g
    exact ⟨e,a,.front b (by rwa [ask_same k])⟩
  | back g r =>
    obtain ⟨e,a,b,k⟩ := choose_support g
    exact ⟨e,a,.back b (by rwa [ask_same k])⟩

theorem Request.select (h : Request n d w u) :
    ∃ e ∈ variants n d, Request n e w u := by
  induction h with
  | nil => exact ⟨0,by simp [variants],.nil⟩
  | @cons n d u v a b h _ ih =>
    obtain ⟨t,g,f⟩ := ih
    obtain ⟨j,k,m⟩ := h.select
    have l : j < 4096 := by unfold choices at k; split at k <;> simp at k <;> omega
    refine ⟨j+4096*t,List.mem_flatMap.mpr ⟨t,g,List.mem_map.mpr ⟨j,k,rfl⟩⟩,
      .cons ?_ ?_⟩
    · rwa [show (j+4096*t)%4096=j by omega]
    rwa [show (j+4096*t)/4096=t by omega]

end Detour

end HP3D.Profile.Runs.Strip
