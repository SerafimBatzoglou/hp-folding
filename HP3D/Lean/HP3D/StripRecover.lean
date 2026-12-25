module

public import HP3D.StripInflate

/-! A single insertion at any zero bridge flag pays for all restored flags plus the full run correction. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

theorem at_zero {i : ℕ} {l : List ℕ} (e : (i::l).length%2=0) (a b : Flags) :
    Inflate (a++false::b) (a++zeros (size (i::l)+1)++false::b) (gross (i::l)+1) := by
  have h := Inflate.add a e (Inflate.stay (false::b))
  have u : 1 ≤ size (i::l) := by rw [size]; have := width i; omega
  rw [show size (i::l)+1=2+(size (i::l)-1) by omega,zeros_add,show zeros 2=[false,false] by rfl]
  simpa only [initial,zeros,List.append_assoc,Nat.add_zero] using h

theorem restore {z : ℕ} (h : 144 ≤ z) :
    ∃ n v : ℕ, n+28 ≤ z ∧ 920*n + stripGain (z+1) ≤ 200*v ∧
      ∀ a b : Flags, Inflate (a++false::b) (a++zeros n++false::b) v := by
  obtain ⟨l,p,e,u,t,_⟩ := all_sizes z h
  cases l with
  | nil => contradiction
  | cons i l => exact ⟨size (i::l)+1,gross (i::l)+1,by omega,by omega,at_zero e⟩

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
