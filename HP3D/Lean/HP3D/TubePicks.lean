module

public import HP3D.TubeWhole

/-! Encode any separated sequence of marked indices by pairs of positive gaps. Unmarked indices impose no letter conditions. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Tube
open Grid Lower FccHP

def Picks (τ : ℕ → Prop) (n k : ℕ) (r : ℕ → ℕ) :=
  (∀ i < k, r i ≤ n ∧ τ (r i)) ∧ (∀ i, i+1 < k → r i + 2 ≤ r (i+1))

variable {n k m a i j : ℕ} {τ : ℕ → Prop} {r : ℕ → ℕ}

theorem support_step {l : Gaps} {b : ℕ} (h : τ a)
    (t : ∀ i ≤ Lower.span l, (core l)[i]? = some .H → τ (a+b+1+i))
    (i : ℕ) (d : i ≤ Lower.span (b::l)) (p : (core (b::l))[i]? = some .H) : τ (a+i) := by
  cases i with
  | zero => exact h
  | succ i =>
    simp only [core,List.getElem?_cons_succ] at p
    simp only [Lower.span,body,List.length_cons,List.length_append,List.length_replicate] at d
    by_cases e : i < b
    · rw [List.getElem?_append_left (by simpa),List.getElem?_replicate] at p
      simp [e] at p
    rw [List.getElem?_append_right (by simpa using le_of_not_gt e),List.length_replicate] at p
    rw [show a+(i+1)=a+b+1+(i-b) by omega]
    exact t _ (by unfold Lower.span; omega) p

theorem Picks.encode (h : Picks τ n k r) (d : 2*m < k) :
    ∃ l, Good l ∧ l.length=m ∧ Supports τ (r 0) l ∧
      r 0 + Lower.span (gaps l) = r (2*m) := by
  induction m generalizing k r with
  | zero =>
    refine ⟨[],by simp [Good],rfl,?_,rfl⟩
    intro i e _
    change i ≤ 0 at e
    rw [Nat.eq_zero_of_le_zero e]
    exact (h.1 _ d).2
  | succ m ih =>
    have z : Picks τ n (k-2) (fun i => r (i+2)) := by
      refine ⟨fun i e => h.1 _ (by omega),fun i e => ?_⟩
      dsimp only
      rw [show i+1+2=i+2+1 by omega]
      exact h.2 _ (by omega)
    obtain ⟨l,g,w,s,b⟩ := ih z (by omega)
    have e := h.2 0 (by omega)
    have f := h.2 1 (by omega)
    change r 0 + 2 ≤ r 1 at e
    change r 1 + 2 ≤ r 2 at f
    change r 2 + Lower.span (gaps l) = r (2*m+2) at b
    let x := r 1-r 0-1
    let y := r 2-r 1-1
    refine ⟨(x,y)::l,?_,by simp [w],?_,?_⟩
    · intro a u
      rcases List.mem_cons.mp u with rfl|o
      · change 0 < x ∧ 0 < y
        unfold x y
        omega
      exact g a o
    · change ∀ i ≤ Lower.span (x::y::gaps l), (core (x::y::gaps l))[i]? = some .H → τ (r 0+i)
      apply support_step (h.1 0 (by omega)).2
      rw [show r 0+x+1 = r 1 by unfold x; omega]
      apply support_step (h.1 1 (by omega)).2
      rw [show r 1+y+1 = r 2 by unfold y; omega]
      exact s
    rw [show gaps ((x,y)::l) = [x,y]++gaps l by rfl,span_append,
      show Lower.span [x,y] = x+y+2 by simp [Lower.span,body]; omega,
      show 2*(m+1)=2*m+2 by omega]
    unfold x y
    omega

theorem isolated {x x' : ℤ} (d : beside x x') (f : Bool) (h : Picks τ n k r)
    (e : 0 < n) : Paid τ x x' f f n ((k-3)/2) := by
  by_cases u : k < 5
  · rw [show (k-3)/2=0 by omega]
    exact ladder_paid d e f τ
  let m := (k-1)/2
  have a : 2*m < k := by unfold m; omega
  obtain ⟨l,g,w,s,b⟩ := h.encode a
  have t := (h.1 _ a).1
  rw [show (k-3)/2=l.length-1 by unfold m at w; omega]
  exact odd (b:=n-r (2*m)) d g s (by omega) (by
    intro q; rw [q,List.length_nil] at w; unfold m at w; omega) f f

end Tube

end HP3D.Profile.Runs.Returns
