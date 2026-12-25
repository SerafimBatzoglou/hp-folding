module

public import HP3D.StripBalance

/-! Get a uniform paid substring from a complete ordinary chain. Short inputs contribute only a fixed constant for any price function. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Train

theorem finite_bound (F : Flags → ℤ) (n : ℕ) :
    ∃ C : ℕ, ∀ f : Flags, f.length ≤ n → F f ≤ C := by
  induction n generalizing F with
  | zero =>
    refine ⟨(F []).toNat,fun f h => ?_⟩
    have : f=[] := by simpa using h
    subst f; omega
  | succ n ih =>
    obtain ⟨a,p⟩ := ih (fun f => F (false::f))
    obtain ⟨b,q⟩ := ih (fun f => F (true::f))
    refine ⟨(F []).toNat+a+b,fun f h => ?_⟩
    cases f with
    | nil => omega
    | cons x f =>
      have e : f.length ≤ n := by simpa using h
      cases x
      · exact (p f e).trans (by omega)
      exact (q f e).trans (by omega)

theorem Balanced.pays {M Z C B : ℕ} {P : Claims} {F : Flags → ℤ}
    (p : Balanced M Z C P) (m : 11 ≤ M) (g : Initial B P F) : Pays F := by
  obtain ⟨k,t⟩ := finite_bound F 2
  let A := M+Z+1187
  refine ⟨12018+4*A,400*A+C+2*B+k,fun f => ?_⟩
  by_cases e : 3 ≤ f.length
  · obtain ⟨i,j,v,r,y⟩ := p.complete m g f e
    obtain ⟨l,h,_,_,_,u,w⟩ := r.restore (Dense.Flexible.same f)
    obtain ⟨a,q,s⟩ := h.offer
    rw [u] at q
    refine ⟨a,q,?_⟩
    unfold A
    omega
  have := t f (by omega)
  exact ⟨0,⟨[],⟨by omega,by simp,by simp⟩,le_rfl,[],f,rfl⟩,by omega⟩

theorem Balanced.steep {M Z C B : ℕ} {P : Claims}
    (p : Balanced M Z C P) (m : 11 ≤ M) (g : Initial B P (bill .steep)) :
    Coverage .steep := (bill_iff .steep).mp (p.pays m g)

end Detour.Library.Train

end HP3D.Profile.Runs.Strip
