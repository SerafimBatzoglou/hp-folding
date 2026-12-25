module

public import HP3D.LongShape

/-! For Nested and Deep, enclose the tube between two selected H sites with the pair payment, then wire each site to its climb. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

namespace Style

def region : Style → Set Cell
  | .double f => Face.flank 0 (Face.rise f) f ∪ (double f).bay ∪ Face.flank 1 (Face.rise f) f
  | c => c.bay

def award (extra : Bool) (k : ℕ) : Style → ℕ
  | .double f => 4+2*f.toNat+extra.toNat+(k-5)/2
  | _ => (k-3)/2

def bank (c : Style) (extra : Bool) := Face.donors c.plus extra

theorem touch {x : ℤ} {f : Bool} {w : Cell}
    (a : w ∈ Face.flank x (Face.rise f) f) (b : w ∈ (double f).bay) :
    w = Face.head x f := by
  obtain ⟨u,v⟩ := Face.flank_pos a
  rcases b with h|h|h
  · subst w; simp at u; rw [← u]; rfl
  · subst w; simp at u; rw [← u]; rfl
  have t := h.2.2
  cases f <;> simp [z,Face.sign] at t v <;> omega

variable {τ : ℕ → Prop} {n k : ℕ} {r : ℕ → ℕ}

theorem doubled (h : Roster τ n k r) (d : 5 ≤ k) (f extra : Bool) :
    Prize (Within τ n) ((double f).bank extra) (double f).region
      ((double f).dock 0) ((double f).dock 1) n (24+10*k) (award extra k (double f)) := by
  obtain ⟨i,j,o,a,b,c,p,q,t⟩ := h.peel d
  have e : 2*(4+2*f.toNat+extra.toNat) ≤
      volume (Face.selectedSites f) + 2*links (Face.selectedSites f) (Face.donors f extra) := by
    rw [Face.internal,Face.donor_count]; omega
  have v := bonus (core_path (double f) t (by omega)) p
    (show τ (i+(j-i)) by rwa [Nat.add_sub_of_le (by omega)]) e
  have l := zero (Face.donors f extra) (Face.wiring (Face.rails 0 f).1 a)
  have g := l.add (ρ:=Within τ n) v (fun _ => touch) (.inl id)
    (fun _ _ z => z.elim) (fun u e h => ⟨by omega,by omega,h⟩)
  have u := zero (Face.donors f extra) (Face.wiring (Face.rails 1 f).2
    (show 0 < n-j by omega))
  have both := g.add (ρ:=Within τ n) u (by
    rintro w (l|l) z
    · have := (Face.flank_pos l).1
      have := (Face.flank_pos z).1
      omega
    exact touch z l) (.inr id) (fun _ _ => id) (fun _ _ z => z.elim)
  rw [show i+(j-i)+(n-j)=n by omega] at both
  apply both.mono (Set.Subset.refl _) (by omega) _ (fun _ _ => id)
  rw [award]
  omega

theorem middle (c : Style) (h : Roster τ n k r) (d : 5 ≤ k) (extra : Bool) :
    Prize (Within τ n) (c.bank extra) c.region (c.dock 0) (c.dock 1)
      n (24+10*k) (award extra k c) := by
  have p := (plain (core_path c h (by omega)) (c.bank extra)).mono
    (Set.Subset.refl _) (show 14+10*((k-3)/2) ≤ 24+10*k by omega) le_rfl (fun _ _ => id)
  cases c with
  | down | up | center => exact p
  | double f => exact doubled h d f extra

end Style

end Long

end HP3D.Profile.Runs.Returns
