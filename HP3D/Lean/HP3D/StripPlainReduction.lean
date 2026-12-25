module

public import HP3D.StripStock

/-! Reduce the corrected PLAIN price on every word to the original uncorrected certificate on complete chains. All constants are uniform in the lengths and number of runs. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense
open Train

def BasicCoverage :=
  ∃ M Z C : ℕ, ∀ f : Flags, 28 ≤ f.length →
    ∃ i j v, Stock M Z i j f v ∧ basic f ≤ 200*(v:ℤ)+C

theorem basic_bound (f : Flags) : basic f ≤ 920*(f.length:ℤ) := by
  induction f with
  | nil => simp [basic]
  | cons x f ih =>
    cases x with
    | false => rw [basic,List.length_cons,Nat.cast_succ]; omega
    | true =>
      rw [basic,List.length_cons,Nat.cast_succ,one_after,Kind.base,Kind.gap]
      split <;> omega

theorem small_price {f w : Flags} {n : ℕ} (h : Short w f n) (e : f.length<28) :
    bill .plain w ≤ 24840 := by
  have k : Spaced (zeros f.length) := by
    simpa using spaced_nil.extend rfl (n:=f.length) (by omega)
  obtain ⟨_,rfl⟩ := (h.choose _ k (length_zeros _)).interior (by simp [zeros])
  have := basic_bound f
  have := h.price
  omega

theorem BasicCoverage.pays (h : BasicCoverage) : Train.Pays (bill .plain) := by
  obtain ⟨M,Z,C,p⟩ := h
  let A := M+Z+1187
  refine ⟨12018+4*A,400*A+C+24840,fun w => ?_⟩
  obtain ⟨f,n,x⟩ := shorten w
  by_cases e : 28 ≤ f.length
  · obtain ⟨i,j,v,r,y⟩ := p f e
    obtain ⟨l,g,_,_,_,u,k⟩ := r.restore x.choose
    obtain ⟨a,o,t⟩ := g.offer
    rw [u] at o
    refine ⟨a,o,?_⟩
    have q := x.price
    unfold A
    omega
  have := small_price x (by omega)
  exact ⟨0,⟨[],⟨by omega,by simp,by simp⟩,le_rfl,[],w,rfl⟩,by omega⟩

theorem BasicCoverage.coverage (h : BasicCoverage) : Coverage .plain :=
  (bill_iff .plain).mp h.pays

theorem reduced (s : Coverage .steep) (b : BasicCoverage) :
    Compact.Layouts indices ∧ Compact.Extra :=
  comparison s b.coverage

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
