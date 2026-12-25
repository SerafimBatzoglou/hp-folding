module

public import HP3D.StripFlags

/-! A binary description of a complete internal payment. Identical flags give the same guarantee for any positive P lengths. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def premium (d : ℕ) : Flags → ℕ
  | [false,false] => ask d true 0
  | [false,true] => ask d true 1
  | [true,false] => ask d false 1
  | _ => 0

def bid (d : ℕ) (f : Flags) := max (plainCost f) (premium d f)

variable {d u n : ℕ} {w : Gaps} {f : Flags}

theorem premium_paid (a : flags w ≠ []) (b : permits d (flags w)) :
    Claim d w (premium d (flags w)) := by
  have l : 0 < w.length := by simpa [flags,List.length_pos_iff] using a
  have g := permits_span b
  have z : Claim d w 0 := .basic l g (Nat.zero_le _)
  match w with
  | [0,0] => exact .front (n:=0) g le_rfl
  | [0,k+1] =>
    have t : Lower.span [0,k+1]=k+1+2 := by simp [Lower.span,body]
    rw [t] at g
    exact .front g le_rfl
  | [k+1,0] =>
    have t : Lower.span [k+1,0]=k+1+2 := by simp [Lower.span,body]
    rw [t] at g
    exact .back g le_rfl
  | [_+1,_+1] => exact z
  | [_] => simpa [flags,premium] using z
  | [] => contradiction
  | _::_::_::_ => simpa [flags,premium] using z

theorem bid_paid (a : flags w ≠ []) (b : permits d (flags w)) :
    Claim d w (bid d (flags w)) := by
  unfold bid
  rcases le_total (plainCost (flags w)) (premium d (flags w)) with h|h
  · rw [max_eq_right h]
    exact premium_paid a b
  rw [max_eq_left h,plain_eq]
  exact .basic (by simpa [flags,List.length_pos_iff] using a) (permits_span b) le_rfl

inductive Quote : ℕ → ℕ → Flags → ℕ → Prop
  | nil {d : ℕ} : Quote 0 d [] 0
  | cons {n d v : ℕ} {a b : Flags} (h : a≠[]) (g : permits (d%4096) a)
      (q : Quote n (d/4096) b v) :
      Quote (n+1) d (a++b) (bid (d%4096) a + v)

theorem Quote.realize (h : Quote n d f u) (e : flags w=f) : Request n d w u := by
  induction h generalizing w with
  | nil =>
    have : w=[] := by simpa [flags] using e
    subst w
    exact .nil
  | cons i g _ ih =>
    obtain ⟨x,y,rfl,rfl,b⟩ := flags_split e
    exact .cons (bid_paid i g) (ih b)

end Detour

end HP3D.Profile.Runs.Strip
