module

public import HP3D.SixGate

/-! Induct on actual H runs, preserving the intervening polar lengths exactly. Reversal reverses the entire list of lengths. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

theorem solid_succ {m : ℕ} (e : 0 < m) : solid (m+1) = 0::solid m := by
  rw [solid,solid,Nat.add_sub_cancel]
  conv => lhs; rw [← Nat.sub_add_cancel e,List.replicate_succ]

theorem first_run (w : Gaps) :
    ∃ m, 0 < m ∧ (w = solid m ∨ ∃ k t, 0 < k ∧ w=solid m ++ k::t) := by
  induction w with
  | nil => exact ⟨1,by decide,.inl rfl⟩
  | cons k w ih =>
    by_cases h : k=0
    · subst k
      obtain ⟨m,e,d⟩ := ih
      refine ⟨m+1,by omega,?_⟩
      rw [solid_succ e]
      rcases d with rfl|⟨u,t,g,rfl⟩
      · exact .inl rfl
      exact .inr ⟨u,t,g,rfl⟩
    exact ⟨1,by decide,.inr ⟨k,w,by omega,rfl⟩⟩

theorem by_runs {P : Gaps → Prop}
    (last : ∀ m, 0 < m → P (solid m))
    (more : ∀ m k w, 0 < m → 0 < k → P w → P (solid m ++ k::w))
    (w : Gaps) : P w := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    obtain ⟨m,e,d⟩ := first_run w
    rcases d with rfl|⟨k,t,g,rfl⟩
    · exact last _ e
    exact more _ _ t e g (ih t (by change t.length < (solid m ++ k::t).length; simp; omega))

theorem split {k : ℕ} (e : 0 < k) (a b : Gaps) (n : ℕ) :
    sizes n (a ++ k::b) = sizes n a ++ sizes 1 b := by
  induction a generalizing n with
  | nil => simp [sizes,e.ne']
  | cons d a ih =>
    simp only [List.cons_append,sizes]
    split
    · exact ih _
    rw [ih,List.cons_append]

theorem zeros (m n : ℕ) : sizes n (List.replicate m 0) = [n+m] := by
  induction m generalizing n with
  | zero => simp [sizes]
  | succ m ih =>
    rw [List.replicate_succ,sizes,ite_eq_left rfl,ih,show n+1+m=n+(m+1) by omega]

theorem single {m : ℕ} (e : 0 < m) : sizes 1 (solid m) = [m] := by
  rw [solid,zeros,show 1+(m-1)=m by omega]

theorem more {m k : ℕ} (e : 0 < m) (d : 0 < k) (w : Gaps) :
    sizes 1 (solid m ++ k::w) = m::sizes 1 w := by
  rw [split d,single e,List.singleton_append]

theorem reverse (w : Gaps) : sizes 1 w.reverse = (sizes 1 w).reverse := by
  induction w using by_runs with
  | last m e => simp [solid,zeros]
  | more m k w e d ih =>
    rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,split d,
      more e d,ih,List.reverse_cons]
    simp [solid,zeros,show 1+(m-1)=m by omega]

end Parse

end Tiles

end HP3D.Profile.Runs
