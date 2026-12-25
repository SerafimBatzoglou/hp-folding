module

public import HP3D.CompactJointRows

/-! Expand the 342 products, including all three shift lengths and the unused square. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

open Credits

def added : List Row := [
  (10,[25,198,492]),
  (10,[25,199,493]),
  (4,[29,31,329,339]),
  (3,[29,51,329,343]),
  (4,[29,53,317,329]),
  (2,[31,31,339,339]),
  (4,[31,43,315,339]),
  (4,[31,53,317,339]),
  (3,[31,57,337,339]),
  (10,[33,186,482]),
  (10,[33,187,483]),
  (10,[33,202,498]),
  (10,[33,203,499]),
  (4,[43,53,315,317]),
  (3,[43,57,315,337]),
  (3,[51,53,317,343]),
  (2,[53,53,317,317]),
  (10,[87,89,374]),
  (10,[88,373,375]),
  (10,[186,480]),
  (10,[187,481]),
  (10,[194,472]),
  (10,[195,473]),
  (10,[196,319,472]),
  (10,[197,319,473]),
  (10,[199,491]),
  (10,[200,494]),
  (10,[201,495]),
  (10,[202,496]),
  (10,[203,497]),
  (10,[205,485]),
  (10,[206,311,484]),
  (10,[207,311,485]),
  (10,[208,486]),
  (10,[209,487]),
  (10,[210,488]),
  (10,[211,489]),
  (10,[212,319,488]),
  (10,[213,319,489]),
  (4,[596,600,602,690]),
  (4,[596,601,602,691]),
  (4,[596,606,608,696]),
  (4,[596,607,608,697]),
  (4,[596,612,614,702]),
  (4,[596,613,614,703]),
  (4,[597,598,692,694]),
  (4,[597,599,693,694]),
  (4,[597,604,698,700]),
  (4,[597,605,699,700]),
  (4,[597,610,704,706]),
  (4,[597,611,705,706]),
  (4,[598,688,692,694]),
  (12,[598,692,694]),
  (4,[598,692,695]),
  (4,[599,688,693,694]),
  (12,[599,693,694]),
  (4,[599,693,695]),
  (4,[600,602,689,690]),
  (12,[600,602,690]),
  (4,[600,603,690]),
  (4,[601,602,689,691]),
  (12,[601,602,691]),
  (4,[601,603,691]),
  (4,[604,688,698,700]),
  (12,[604,698,700]),
  (4,[604,698,701]),
  (4,[605,688,699,700]),
  (12,[605,699,700]),
  (4,[605,699,701]),
  (4,[606,608,689,696]),
  (12,[606,608,696]),
  (4,[606,609,696]),
  (4,[607,608,689,697]),
  (12,[607,608,697]),
  (4,[607,609,697]),
  (4,[610,688,704,706]),
  (12,[610,704,706]),
  (4,[610,704,707]),
  (4,[611,688,705,706]),
  (12,[611,705,706]),
  (4,[611,705,707]),
  (4,[612,614,689,702]),
  (12,[612,614,702]),
  (4,[612,615,702]),
  (4,[613,614,689,703]),
  (12,[613,614,703]),
  (4,[613,615,703])]

def chosen := Clear.chosen ++ added

set_option maxHeartbeats 50000000 in
theorem selection : chosen.length = 342 ∧ Slot.covered chosen := by
  unfold Slot.covered
  decide +kernel

def pair (z : ℕ → ℝ) (i j : ℕ) :=
  1/2*z (i+43)*z (j+29)*(z (i+53)*z (j+31)+z (i+31)*z (j+53))

def late (z : ℕ → ℝ) (i j : ℕ) :=
  3/8*z (i+51)*(z (j+31)*z (i+53)+z (i+29)*z (j+43))*z (j+57)

def free (z : ℕ → ℝ) (i j : ℕ) :=
  5/4*z (i+87)*z (i+89)*z (j+88)

def streak (z : ℕ → ℝ) (i j : ℕ) :=
  5/4*(z (i+186)*(z (j+194)+z (i+33)*z (j+196)) +
    z (i+187)*(z (j+195)+z (i+33)*z (j+197)) +
    z (i+202)*(z (j+210)+z (i+33)*z (j+212)) +
    z (i+203)*(z (j+211)+z (i+33)*z (j+213)) +
    z (i+198)*z (i+25)*z (j+206) +
    z (i+199)*(z (j+205)+z (i+25)*z (j+207))+z (i+200)*z (j+208) +
    z (i+201)*z (j+209))

def shift (z : ℕ → ℝ) (i j k : ℕ) :=
  (z (i+k)*z (j+k+2)+z (i+k+1)*z (j+k+3)) *
    (3/2*z (j+k+4)+1/2*z (j+k+5)+1/2*z (j+k+4)*(z (i+597)+z (j+596)))

def extra (z : ℕ → ℝ) (i j u v : ℕ) :=
  pair z i j + late z i j + free z i j + streak z i j +
    shift z u v 598 + shift z u v 604 + shift z u v 610

def spare (z : ℕ → ℝ) :=
  1/4*(z 53*z 317+z 31*z 339)^2

set_option maxHeartbeats 16000000 in
theorem values (z : ℕ → ℝ) :
    sum z added / 8 = extra z 0 286 0 92 + extra z 286 0 92 0 + spare z := by
  norm_num [sum,added,term,extra,spare,pair,late,free,streak,shift]
  ring

def raw (z : ℕ → ℝ) (i j u v : ℕ) := Clear.raw z i j + extra z i j u v

theorem kept {p : ArcId → ℝ} (h : Flow p) :
    7/2 + col p 2 - (9*col p 1 - Run.discount (col p)) * (col p 2 + col p 4) +
      raw (col p) 0 286 0 92 + raw (col p) 286 0 92 0 + Merge.squares (col p) ≤ score (col p) := by
  have e := Slot.retain h selection.2
  rw [chosen,Credits.join] at e
  have s : 0 ≤ spare (col p) := by unfold spare; positivity
  unfold score raw
  linarith only [Run.upper h,e,Clear.expansion (col p),values (col p),s]

end Six

end
end HP3D.Profile.Compact
