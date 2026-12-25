module

public import HP3D.Cancel
public import HP3D.Enumerate

/-! Bit masks of the twelve directions. All bit indices are derived
from the same explicit list used to enumerate folds. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper Search Check Finset

def ix (p : Site) := compass.idxOf p
def pack (ps : List Site) := ps.foldr (fun p n => (2^ix p) ||| n) 0
def code (s : Finset Site) := pack (compass.filter (· ∈ s))
def bit (n : ℕ) (p : Site) := n >>> ix p % 2

theorem stored (p : Site) : p ∈ compass ↔ p ∈ dirs := by
  exact ⟨(show ∀ d ∈ compass, d ∈ dirs by decide) p,(show ∀ d ∈ dirs, d ∈ compass by decide) p⟩

theorem ix_lt {p : Site} (h : p ∈ dirs) : ix p < 12 :=
  List.idxOf_lt_length_iff.mpr ((stored p).mpr h)

theorem ix_inj {p q : Site} (hp : p ∈ dirs) (hq : q ∈ dirs) (e : ix p = ix q) : p = q := by
  have ep := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((stored p).mpr hp))
  have eq := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((stored q).mpr hq))
  unfold ix at e
  rw [← ep,← eq]
  exact getElem_congr rfl e _

theorem pack_spec (ps : List Site) (i : ℕ) :
    (pack ps).testBit i = true ↔ ∃ p ∈ ps, ix p = i := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    change (2^ix p ||| pack ps).testBit i = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    grind

theorem code_spec (s : Finset Site) (i : ℕ) :
    (code s).testBit i = true ↔ ∃ p ∈ dirs, p ∈ s ∧ ix p = i := by
  simp only [code,pack_spec,List.mem_filter,stored,decide_eq_true_eq,and_assoc]

theorem code_lt (s : Finset Site) : code s < 4096 := by
  apply Nat.lt_pow_two_of_testBit (n:=12)
  intro i hi
  by_contra! h
  obtain ⟨p,hp,_,rfl⟩ := (code_spec s i).mp (by simpa using h)
  exact Nat.not_lt.mpr hi (ix_lt hp)

theorem test (s : Finset Site) {p : Site} (hp : p ∈ dirs) :
    (code s).testBit (ix p) ↔ p ∈ s := by
  rw [code_spec]
  exact ⟨fun ⟨_,hq,h,e⟩ => ix_inj hq hp e ▸ h,fun h => ⟨p,hp,h,rfl⟩⟩

theorem bit_spec (s : Finset Site) {p : Site} (hp : p ∈ dirs) :
    bit (code s) p = if p ∈ s then 1 else 0 := by
  have t := test s hp
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at t
  unfold bit
  rw [Nat.shiftRight_eq_div_pow]
  split
  · exact t.mpr ‹_›
  · have n : code s / 2 ^ ix p % 2 ≠ 1 := fun h => ‹p ∉ s› (t.mp h)
    omega

theorem code_eq {s t : Finset Site} (hs : s ⊆ dirs) (ht : t ⊆ dirs) :
    code s = code t ↔ s = t := by
  refine ⟨fun h => ?_,congrArg _⟩
  ext p
  by_cases a : p ∈ dirs
  · rw [← test s a,h,test t a]
  exact iff_of_false (fun b => a (hs b)) (fun b => a (ht b))

theorem code_inter (s t : Finset Site) : code (s ∩ t) = code s &&& code t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,code_spec,mem_inter]
  constructor
  · rintro ⟨p,hp,⟨a,b⟩,rfl⟩
    exact ⟨⟨p,hp,a,rfl⟩,p,hp,b,rfl⟩
  rintro ⟨⟨p,hp,a,rfl⟩,q,hq,b,e⟩
  exact ⟨p,hp,⟨a,ix_inj hq hp e ▸ b⟩,rfl⟩

theorem code_subset {s t : Finset Site} (h : s ⊆ t) : code s &&& code t = code s := by
  rw [← code_inter,inter_eq_left.mpr h]

def pc (n : ℕ) := (compass.map (bit n)).sum

theorem pc_spec {s : Finset Site} (hs : s ⊆ dirs) : pc (code s) = s.card := by
  have e : compass.toFinset = dirs := by decide +kernel
  have r : dirs.filter (· ∈ s) = s := by ext p; simp [and_iff_right_of_imp (@hs p)]
  rw [pc,← List.sum_toFinset _ (show compass.Nodup by decide),e]
  conv_rhs => rw [← r,card_filter]
  exact sum_congr rfl fun _ a => bit_spec _ a

def pc6 (n : ℕ) := get 0xd6cb23b238dab238da8da691b238da8da6918da691691448 n 3
def count (n : ℕ) := pc6 (n % 64) + pc6 (n >>> 6)

set_option maxHeartbeats 6000000 in
theorem count_check : every 64 fun i => every 64 fun j =>
    decide (count (64*i+j) = pc (64*i+j)) := by decide +kernel

theorem count_spec {s : Finset Site} (hs : s ⊆ dirs) : count (code s) = s.card :=
  by
    have h := count_check
    simp only [every_spec,decide_eq_true_eq] at h
    have := code_lt s
    have e := h (code s / 64) (by omega) (code s % 64) (by omega)
    rw [Nat.div_add_mod] at e
    exact e.trans (pc_spec hs)

end HP3D.Mask
