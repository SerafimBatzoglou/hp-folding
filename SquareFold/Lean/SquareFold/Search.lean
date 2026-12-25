module

public import SquareFold.Fan

/-! A finite implementation of Section 3.1. Instead of searching for a
high-degree H first, try the same templates over three length parameters.
All comparisons are on scores of explicitly constructed legal walks. -/
@[expose] public section
namespace SquareFold.Fan
open SquareHP

variable {w : Word}

def better (f g : Fold w) : Fold w := if f.score < g.score then g else f

theorem better_score (f g : Fold w) :
    (better f g).score = max f.score g.score := by
  unfold better
  split <;> omega

def sweep (f : ℕ → Fold w) : ℕ → Fold w
  | 0 => f 0
  | n+1 => better (sweep f n) (f (n+1))

theorem sweep_le (f : ℕ → Fold w) {i n : ℕ} (h : i ≤ n) :
    (f i).score ≤ (sweep f n).score := by
  induction n with
  | zero => rw [show i=0 by omega,sweep]
  | succ n ih =>
    rw [sweep,better_score]
    by_cases hi : i = n+1
    · rw [hi]; exact le_max_right _ _
    exact le_trans (ih (by omega)) (le_max_left _ _)

/-- Parameters are o, u-1 and v-1. In the endpoint template z=o+1. -/
def candidates (w : Word) (o i j : ℕ) : Fold w :=
  let a : 1 ≤ (i:ℤ)+1 := by omega
  let b : 1 ≤ (j:ℤ)+1 := by omega
  let c : 1 ≤ (o:ℤ)+1 := by omega
  better (atStart w a b c)
    (better
      (better (draw w false o a b (x := 0) (by decide) (by decide))
              (draw w false o a b (x := 1) (by decide) (by decide)))
      (better (draw w true o a b (x := 0) (by decide) (by decide))
              (draw w true o a b (x := 1) (by decide) (by decide))))

def search (w : Word) : Fold w :=
  sweep (fun o => sweep (fun i => sweep (candidates w o i) w.length) w.length) w.length

theorem tried {o i j : ℕ} (ho : o ≤ w.length) (hi : i ≤ w.length)
    (hj : j ≤ w.length) : (candidates w o i j).score ≤ (search w).score := by
  unfold search
  refine le_trans ?_ (sweep_le _ ho)
  refine le_trans ?_ (sweep_le _ hi)
  exact sweep_le _ hj

theorem tried_turn (rev : Bool) {o u v x : ℤ} (a : 1 ≤ u) (b : 1 ≤ v)
    (c : 0 ≤ x) (d : x ≤ 1) (e : 0 ≤ o) (ho : o ≤ w.length)
    (hu : u ≤ w.length) (hv : v ≤ w.length) :
    (draw w rev o a b c d).score ≤ (search w).score := by
  have H := tried (w := w) (o := o.toNat) (i := (u-1).toNat) (j := (v-1).toNat)
    (by omega) (by omega) (by omega)
  apply le_trans _ H
  unfold candidates
  have eo : (o.toNat : ℤ) = o := by omega
  have eu : ((u-1).toNat : ℤ)+1 = u := by omega
  have ev : ((v-1).toNat : ℤ)+1 = v := by omega
  simp only [better_score,eo,eu,ev]
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;> cases rev <;> omega

theorem tried_triple {u v z : ℤ} (a : 1 ≤ u) (b : 1 ≤ v) (c : 1 ≤ z)
    (hu : u ≤ w.length) (hv : v ≤ w.length) (hz : z ≤ w.length) :
    (atStart w a b c).score ≤ (search w).score := by
  have H := tried (w := w) (o := (z-1).toNat) (i := (u-1).toNat) (j := (v-1).toNat)
    (by omega) (by omega) (by omega)
  refine le_trans ?_ H
  unfold candidates
  rw [better_score]
  apply le_max_of_le_left
  have eu : ((u-1).toNat : ℤ)+1 = u := by omega
  have ev : ((v-1).toNat : ℤ)+1 = v := by omega
  have ez : ((z-1).toNat : ℤ)+1 = z := by omega
  simp only [eu,ev,ez,le_refl]

end SquareFold.Fan
