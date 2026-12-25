module

public import SquareHP.Panel
public import SquareHP.Grid

/-! Convert the geometric perimeter test to a comparison of actual
    program entries. The interval is half open in zero-based ranks. -/
@[expose] public section
namespace SquareHP.Rails

namespace RankList
variable {n k : ℕ} (R : RankList n k) (d : ℕ → ℕ)

def spacers (i : ℕ) := Finset.Ico (R.atCol i) (R.atCol (i+1))
def mass (i : ℕ) := ∑ x ∈ R.spacers i, d x

theorem mem_spacers {i a : ℕ} (ok : i+1 < k) : a ∈ R.spacers i ↔ R.Holds i a := by
  simp [spacers,Holds,ok]

theorem contains {i a : ℕ} (u : R.Holds i a) : d a ≤ R.mass d i :=
  Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) ((R.mem_spacers u.1).mpr u)

/-- Allow one exceptional charge, even if its position is outside the interval. -/
theorem upper {i e a : ℕ} (ok : i+1 < k) (exception : d a ≤ 118 + e)
    (other : ∀ x, R.Holds i x → x ≠ a → d x ≤ 118) :
    R.mass d i ≤ n*118+e := by
  have cost (x) (hx : x ∈ R.spacers i) :
      d x ≤ 118 + if x = a then e else 0 := by
    by_cases eq : x = a
    · simpa [eq] using exception
    · simpa [eq] using other x ((R.mem_spacers ok).mp hx) eq
  have t := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,smul_eq_mul] at t
  have count : (R.spacers i).card ≤ n := by
    have := R.bound _ ok
    rw [spacers,Nat.card_Ico]
    omega
  unfold mass
  split at t <;> omega

end RankList

namespace Size.Program
variable {s : Size} (B : s.Program)

theorem sum_length {x y : HPos B.schedule.tape.word} {r : ℕ}
    (u : B.lineNo x = r) (v : B.lineNo y = r) (le : B.loc x ≤ B.loc y) :
    spacing x y = ∑ a ∈ Finset.Ico (B.loc x) (B.loc y), B.intra r a := by
  have eq := B.line_eq.mp (v.trans u.symm)
  have len := B.loc_bound y
  rw [v,← u] at len
  have a := B.schedule.interval (B.arm x).isLt (j := B.loc x) (n := B.loc y-B.loc x)
    (by rw [Nat.add_sub_of_le le]; exact len)
  dsimp only at a
  rw [Nat.add_sub_of_le le] at a
  rw [spacing,B.time_of x,B.time_of y,eq,Finset.sum_Ico_eq_sum_range,← u]
  change (if (B.arm x).val < 11 then B.schedule.time (B.arm x).val (B.loc y) =
      B.schedule.time (B.arm x).val (B.loc x) +
      ∑ i ∈ Finset.range (B.loc y-B.loc x), B.intra (B.lineNo x) (B.loc x+i)
    else B.schedule.time (B.arm x).val (B.loc x) =
      B.schedule.time (B.arm x).val (B.loc y) +
      ∑ i ∈ Finset.range (B.loc y-B.loc x), B.intra (B.lineNo x) (B.loc x+i)) at a
  split at a <;> omega

variable (f : Fold B.schedule.tape.word) (low : 672*(s.ceiling-f.score) < s.mobile)
  {l : ℕ} (h : Block l)

noncomputable def intervalLength (r : Fin 5) (i : ℕ) :=
  (B.grid f low h r).mass (B.intra (l+r.val)) i

noncomputable def trackAt (i : ℕ) := B.pickTrack f l ((B.numbered f low h).atCol i)

theorem length_eq (r : Fin 5) {i : ℕ} (ok : i+1 < (B.centers f l).card) :
    spacing (B.trackAt f low h i (l+r.val)) (B.trackAt f low h (i+1) (l+r.val)) =
    B.intervalLength f low h r i := by
  have U (j) := (B.local_aligned f l).row _ ((B.numbered f low h).valid j) (l+r.val)
    (by omega) (by omega)
  exact B.sum_length (U i) (U (i+1)) ((B.grid f low h r).strict i _ (by omega) ok).le

theorem interval_test {a b c : Fin 5} (ab : a.val+1 = b.val) (bc : b.val+1 = c.val)
    {i j : ℕ} (holds : (B.grid f low h b).Holds i j)
    {V : ℤ} (side : 3 ≤ V) (load : V^2-V ≤ (B.intra (l+b.val) j : ℤ)) :
    4*V < 4 + (B.intervalLength f low h a i : ℤ) + B.intervalLength f low h c i := by
  have mid := (B.grid f low h b).contains (B.intra (l+b.val)) holds
  have U : V^2-V ≤ (B.intervalLength f low h b i : ℤ) := load.trans (Int.ofNat_le.mpr mid)
  rw [← B.length_eq f low h b holds.1] at U
  have e := (B.local_aligned f l).perimeter low ((B.numbered f low h).valid i)
    ((B.numbered f low h).valid (i+1)) (l := l+a.val) (h := l+c.val) (m := l+b.val)
    (by omega) (by omega) (by omega) (by omega) side U
  rw [← B.length_eq f low h a holds.1,← B.length_eq f low h c holds.1]
  unfold trackAt
  omega

end Size.Program
end SquareHP.Rails
