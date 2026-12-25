module

public import HP3D.CompactMergeForms

/-! Translate the certified integer cubic to the real inequality of MERGE_CUBIC (3). -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor
open Finset
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {z : Stats} {n m u w J o a : ℝ}

theorem Eligible.valid (e : Eligible z n m u w J o a) (i : ℕ) :
    0 ≤ Wide.Tensor.value 12 (coords z n m u w J o a) (prices i) := by
  change 0 ≤ eval _ _
  unfold prices
  split
  · rw [at0]
    exact e.nn 0
  · rw [at1]
    exact e.nn 1
  · rw [at2]
    exact e.nn 2
  · rw [at3]
    exact e.nn 3
  · rw [at4]
    exact e.nn 4
  · rw [at5]
    exact e.nn 5
  · rw [at6]
    exact e.nn 6
  · rw [at7]
    exact e.nn 7
  · rw [at8]
    exact e.nn 8
  · rw [at9]
    exact e.nn 9
  · rw [at10]
    exact e.nn 10
  · rw [at11]
    exact e.nn 11
  · rw [at12]
    linarith only [e.blocks]
  · rw [at13]
    linarith only [e.steep]
  · rw [at14]
    linarith only [e.plain]
  · rw [at15]
    linarith only [e.merged]
  · rw [at16]
    linarith only [e.free]
  · rw [at17]
    linarith only [e.limit]
  · rw [at18]
    linarith only [e.ratio]
  · rw [at19]
    linarith only [e.left]
  · rw [at20]
    linarith only [e.right]
  rw [at0]
  exact e.nn 0

def per (z : Stats) (n m u w J o : ℝ) :=
  let μ := z.G+z.v
  let B := 1-μ
  (-μ)*(z.x-n+u) + 9/4*(z.x-n)*(μ-z.R+μ*J+B*w) +
    ((B-z.R+J)*m+B*(w+o))*(153/50*n+u) +
    5/4*(z.G-z.R-n)*w*(n-u) +
    w*((1-z.x)*(z.G-z.x-z.v)-μ*(n-u))

def gap (z : Stats) (n m u w J o : ℝ) :=
  let t := z.G+z.v-z.R
  z.base - 7*z.x*(z.G+z.v) + t*(n*m+u*w) +
    (19/50*t-361/5000)*(n*n+n*m+m*m) +
    per z n m u w J o + per z m n w u J o

set_option maxHeartbeats 6000000 in
theorem real_value (z : Stats) (n m u w J o a : ℝ) :
    polynomial 12 (coords z n m u w J o a) main = (scale:ℝ)*gap z n m u w J o := by
  have read (q : ℕ → ℝ) (t : Form) : Wide.Tensor.value 12 q t = eval q t := rfl
  simp only [polynomial,main,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    monomial,read,
    at2,at4,at21,at22,at23,at24,at25,
    at26,at27,at28,at29,at30,at31,at32,
    at33,at34,at35,at36,at37,at38,at39,
    at40,at41,at42,at43,at44,at45,gap,per,scale]
  push_cast
  ring

theorem Eligible.bound (e : Eligible z n m u w J o a) : 0 ≤ gap z n m u w J o := by
  have b := nonnegative e.nn e.valid
  rw [real_value] at b
  exact nonneg_of_mul_nonneg_right b (by norm_num [scale])

theorem symmetric_gap (z : Stats) (n m u w J o : ℝ) :
    gap z n m u w J o = gap z m n w u J o := by
  unfold gap
  ring

end
end HP3D.Profile.Compact.Merge
