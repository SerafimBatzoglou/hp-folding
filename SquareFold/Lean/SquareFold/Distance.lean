module

public import SquareFold.Compression
public import SquareFold.Moves

/-! Measuring clockwise distances in a sample. Lifting from the short
alphabet preserves parity and every exact test at one or two. -/
@[expose] public section
namespace SquareFold.Circle
open SquareHP Rung
variable {n : ℕ} {w : Word} {s : Finset (Idx w)}

structure Stretch (x y : ℤ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ y
  parity : x%2 = y%2
  small : x ≤ 2 → x = y

namespace Stretch
variable {a b c d : ℤ}

theorem self (h : 0 ≤ a) : Stretch a a := ⟨h,le_rfl,rfl,fun _ => rfl⟩

theorem add (h : Stretch a b) (k : Stretch c d) : Stretch (a+c) (b+d) := by
  rcases h with ⟨_,_,_,_⟩
  rcases k with ⟨_,_,_,_⟩
  constructor <;> omega

theorem price (h : Stretch a b) : Layer.point a = Layer.point b := by
  rcases h with ⟨_,_,_,_⟩
  unfold Layer.point
  split_ifs <;> omega

theorem two (h : Stretch a b) : a = 2 ↔ b = 2 := by
  rcases h with ⟨_,_,_,_⟩
  omega

theorem one (h : Stretch a b) : a = 1 ↔ b = 1 := by
  rcases h with ⟨_,_,_,_⟩
  omega
end Stretch

def pre (g : Fin n → ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => pre g i + (if h : i < n then (g ⟨i,h⟩ : ℤ) else 0)

theorem pre_stretch (g : Fin n → ℕ) (a b : ℕ) (h : a ≤ b) :
    Stretch (pre (lower g) b - pre (lower g) a) (pre g b - pre g a) := by
  induction b, h using Nat.le_induction with
  | base => rw [sub_self,sub_self]; exact .self le_rfl
  | succ i _ ih =>
    rw [pre,pre,add_sub_right_comm,add_sub_right_comm (pre g i)]
    apply ih.add
    split
    · rename_i hi
      let d := g ⟨i,hi⟩
      change Stretch (digit d) d
      have bnd := digit_le d
      have par := digit_parity d
      have sml : digit d ≤ 2 → digit d = d := digit_exact
      constructor <;> omega
    exact .self le_rfl

/-- For two distinct ranks, measure from i inclusive up to j exclusive,
wrapping exactly when the second rank precedes the first. -/
def dist (g : Fin n → ℕ) (i j : Fin n) :=
  if i.val ≤ j.val then pre g j.val - pre g i.val
  else pre g n - pre g i.val + pre g j.val

@[simp] theorem dist_self (g : Fin n → ℕ) (i : Fin n) : dist g i i = 0 := by
  simp [dist]

theorem dist_compl (g : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    pre g n - dist g i j = dist g j i := by
  have : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold dist
  split_ifs <;> omega

theorem dist_stretch (g : Fin n → ℕ) (i j : Fin n) :
    Stretch (dist (lower g) i j) (dist g i j) := by
  unfold dist
  split
  · exact pre_stretch g _ _ ‹_›
  have k := pre_stretch g 0 j.val (Nat.zero_le _)
  rw [pre,pre,sub_zero,sub_zero] at k
  exact (pre_stretch g _ _ i.isLt.le).add k

theorem dist_nonneg (g : Fin n → ℕ) (i j : Fin n) : 0 ≤ dist g i j := by
  have h := dist_stretch g i j
  exact h.nonneg.trans h.bound

theorem ordered_dist (g f : Fin n → ℕ) (a i j : Fin n) (h : dist g a i < dist g a j) :
    dist f a j - dist f a i = dist f i j := by
  have l := dist_nonneg g j i
  unfold dist at *
  split_ifs at * <;> omega

theorem diff_stretch (g : Fin n → ℕ) (a i j : Fin n)
    (h : dist (lower g) a i < dist (lower g) a j) :
    Stretch (dist (lower g) a j - dist (lower g) a i) (dist g a j - dist g a i) := by
  rw [ordered_dist _ _ _ _ _ h,ordered_dist _ g _ _ _ h]
  exact dist_stretch g i j

theorem pre_gap (z i : Fin s.card) (hz : z.val = 0) :
    pre (gap s) i.val = (index s i).val - ((index s z).val : ℤ) := by
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero =>
    have eq : (⟨0,hk⟩ : Fin s.card) = z := Fin.ext hz.symm
    rw [eq,hz,pre,sub_self]
  | succ k ih =>
    let i : Fin s.card := ⟨k,by omega⟩
    have f : i.val+1 < s.card := hk
    have eq : next i = ⟨k+1,hk⟩ := by simp [next,f,i]
    have inc := forward i f
    rw [pre,dite_eq_left i.isLt,ih i.isLt,← eq]
    change (index s i).val - ((index s z).val : ℤ) + (gap s i : ℤ) = _
    rw [gap,ite_eq_left f]
    omega

theorem period_gap (ne : 0 < s.card) : pre (gap s) s.card = period w := by
  let z : Fin s.card := ⟨0,ne⟩
  let i : Fin s.card := ⟨s.card-1,by omega⟩
  have hn : i.val+1 = s.card := by dsimp [i]; omega
  have eq : next i = z := by simp [next,hn,z]
  have l := seam i hn.ge
  have h : pre (gap s) (i.val+1) = period w := by
    rw [pre,dite_eq_left i.isLt,pre_gap z i rfl]
    change (index s i).val - ((index s z).val : ℤ) + (gap s i : ℤ) = _
    simp only [gap,eq,hn,lt_self_iff_false,↓reduceIte] at l ⊢
    omega
  rwa [hn] at h

theorem dist_gap (a i : Fin s.card) :
    dist (gap s) a i = tick (period w) (index s a).val (index s i).val := by
  have ne : 0 < s.card := Nat.zero_lt_of_lt a.isLt
  let z : Fin s.card := ⟨0,ne⟩
  have same : a.val ≤ i.val ↔ (index s a).val ≤ (index s i).val :=
    (index s).le_iff_le.symm
  rw [dist,period_gap ne,pre_gap z a rfl,pre_gap z i rfl,tick]
  split_ifs <;> omega

theorem dist_present (a i : Fin s.card) :
    Present s (period w) (index s a).val (dist (gap s) a i) :=
  ⟨index s i,mem s i,(dist_gap a i).symm⟩

end SquareFold.Circle
