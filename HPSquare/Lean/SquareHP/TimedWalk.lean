module

public import SquareHP.RimCorners

/-! Realize a Travel proof by times along its unit steps, preserving
    a marked joining time. The walk need not be injective. -/
@[expose] public section
namespace SquareHP

structure TimedWalk (a b : Site) (n : ℕ) (T : Finset Site) (v : ℕ → Site) : Prop where
  start : v 0 = a
  stop : v n = b
  step : ∀ i, i < n → Adj (v i) (v (i+1))
  hits : ∀ x ∈ T, ∃ i, i ≤ n ∧ v i = x

namespace TimedWalk
variable {a b c : Site} {n m : ℕ} {T U : Finset Site} {v w : ℕ → Site}
  (p : TimedWalk a b n T v)
include p

theorem concat (q : TimedWalk b c m U w) :
    ∃ u, TimedWalk a c (n+m) (T ∪ U) u ∧ u n = b := by
  let u (i : ℕ) := if i ≤ n then v i else w (i-n)
  have first (i : ℕ) (le : i ≤ n) : u i = v i := ite_eq_left le
  have last (i : ℕ) (le : n ≤ i) : u i = w (i-n) := by
    rcases le.eq_or_lt with rfl|lt
    · rw [first _ le_rfl,p.stop,Nat.sub_self,q.start]
    · exact ite_eq_right lt.not_ge
  refine ⟨u,⟨(first _ (Nat.zero_le _)).trans p.start,?_,?_,?_⟩,
    (first n le_rfl).trans p.stop⟩
  · rw [last _ (by omega),Nat.add_sub_cancel_left,q.stop]
  · intro i h
    by_cases e : i < n
    · rw [first i e.le,first (i+1) e]
      exact p.step i e
    · rw [last i (by omega),last (i+1) (by omega),show i+1-n = i-n+1 by omega]
      exact q.step _ (by omega)
  · intro x hx
    rcases Finset.mem_union.mp hx with r|r
    · obtain ⟨i,l,h⟩ := p.hits x r
      exact ⟨i,by omega,(first i l).trans h⟩
    · obtain ⟨i,l,h⟩ := q.hits x r
      exact ⟨n+i,by omega,by rw [last _ (by omega),Nat.add_sub_cancel_left,h]⟩

theorem bound {i j : ℕ} (l : i ≤ j) (u : j ≤ n) :
    Box.dist (v i) (v j) ≤ (j:ℤ)-i := by
  have h := (Travel.chain v i j l (fun t _ lt => p.step t (lt.trans_le u))).distance
  omega

end TimedWalk

theorem Travel.timed {a b : Site} {n : ℕ} {T : Finset Site} (p : Travel a b n T) :
    ∃ v, TimedWalk a b n T v := by
  induction p with
  | here x =>
    exact ⟨fun _ => x,rfl,rfl,by omega,fun _ h =>
      ⟨0,le_rfl,(Finset.mem_singleton.mp h).symm⟩⟩
  | @step x y e =>
    refine ⟨fun i => if i = 0 then x else y,rfl,rfl,?_,?_⟩
    · intro i h
      have : i = 0 := by omega
      subst i
      exact e
    · intro z h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,le_rfl,rfl⟩
  | join _ _ h k =>
    obtain ⟨_,u⟩ := h
    obtain ⟨_,w⟩ := k
    obtain ⟨v,t,_⟩ := u.concat w
    exact ⟨v,t⟩

end SquareHP
