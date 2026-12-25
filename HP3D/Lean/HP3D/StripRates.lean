module

public import HP3D.StripDonor

/-! Four bits for each possible restored position. Bit r certifies at least r+1 neighbors. The same prices may be shared by every ordering of the same retained sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

abbrev Claims := List (ℕ × List ℕ)

def confirm (p : Panel) (t : Claims) :=
  t.all (fun e => decide (e.2.length ≤ 4) && confirms p e.1 e.2)

def thresholds : Claims → ℕ
  | [] => 0
  | (j,l)::t => ((bit l.length - 1) <<< (4*j)) ||| thresholds t

def Covers (D : Finset Site) (T : ℕ) :=
  ∀ k, T.testBit k → k%4+1 ≤ links {atSite (k/4)} D

def pays (T i v : ℕ) :=
  (v == 0) || (decide (v ≤ 4) && T.testBit (4*i+(v-1)))

variable {p : Panel} {D : Finset Site} {T i v : ℕ} {t : Claims}

theorem verified (h : confirm p t = true) : Covers p.bank (thresholds t) := by
  induction t with
  | nil => simp [Covers,thresholds]
  | cons e t ih =>
    obtain ⟨j,l⟩ := e
    simp only [confirm,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro k a
    rw [thresholds,Nat.testBit_or,Bool.or_eq_true] at a
    rcases a with a|a
    · rw [Nat.testBit_shiftLeft] at a
      simp only [bit,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at a
      have g := confirmed h.1.2
      rw [show k/4=j by omega]
      omega
    exact ih h.2 _ a

theorem Covers.links_at (g : Covers D T) (h : pays T i v = true) :
    v ≤ links {atSite i} D := by
  simp only [pays,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with rfl|⟨m,e⟩
  · exact Nat.zero_le _
  have r := g _ e
  rw [show (4*i+(v-1))/4=i by omega] at r
  omega

end Detour

end HP3D.Profile.Runs.Strip
