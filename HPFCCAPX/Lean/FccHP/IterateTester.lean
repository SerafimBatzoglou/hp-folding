module

public import FccHP.IterateChecks

/-! Build the assignment tester for any exact presentation of the protected verifier. -/
@[expose] public section
namespace FccHP.Iterate
open Expander Mix Power Normalize Compare
variable {V X Y I J A : Type} {m n N t : ℕ}

open Test.Symbols Protect
variable {l : ℕ}

def valid (accept : Bits l → Bool) (c : Normalize.Word (length l)) :=
  recognize accept (booleans _ c) = true

theorem exists_valid (accept : Bits l → Bool) (pos : 0 < l) (yes : Yes accept) :
    ∃ c, valid accept c := by
  obtain ⟨w,ok⟩ := yes
  exact ⟨(booleans _).symm (send w),(recognized pos accept _).mpr
    ⟨w,ok,((booleans _).apply_symm_apply _).symm⟩⟩

theorem clear (pos : 0 < t) (hm : 0 < m) (hn : 0 < N) (d v : ℕ)
    (h : 1/(t:ℚ) * (d/N) ≤ v/m) :
    m*d ≤ t*v*N := by
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [mul_comm (d:ℚ),← mul_assoc,mul_comm (v:ℚ)] at h
  exact_mod_cast h

variable {B : System (length l)} {accept : Bits l → Bool}

theorem Good.tester (p : Good B (valid accept) (1/t)) (pos : 0 < l) (ht : 0 < t) :
    Tester B.checks B.inputs accept t := by
  constructor
  · intro c hc
    have g : valid accept ((booleans _).symm c) := by simpa [valid] using hc
    obtain ⟨u,e,ok⟩ := p.complete _ g
    refine ⟨u,?_,fun i => (B.passes u i).mpr (ok i)⟩
    rw [System.agrees,e,Equiv.apply_symm_apply]
  intro yes u
  obtain ⟨c,hc,b⟩ := p.close (exists_valid accept pos yes) u
  refine ⟨booleans _ c,hc,?_⟩
  rw [System.agrees,System.failures]
  rw [distance,System.error,rate,Fintype.card_fin] at b
  exact clear ht (p.pos.trans_le p.enough) p.pos _ _ b

theorem Exact.tester (p : Exact B (valid accept)) (pos : 0 < l) (big : target 16 ≤ t) :
    Tester (B.amplified t).checks (B.amplified t).inputs accept t :=
  (p.amplified big).tester pos ((target_positive _).trans_le big)
end FccHP.Iterate
