module

public import SquareFold.LaneOverlap

/-! A boundary between consecutive rows can record a forced suborder
in the unfinished block. An ordinary boundary carries only a key. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Orbit

structure Mark where
  base : ℕ
  k : ℕ
  j : ℕ
  r : ℕ

def plain (x : ℕ) : Mark := ⟨x,0,0,0⟩
def enter (k x j r : ℕ) : Mark :=
  if j = 0 then plain (lower k x) else ⟨lower k x,k,j,r⟩
def leave (k x j r : ℕ) : Mark :=
  if j = 0 then plain (upper k x) else ⟨lower k x,k,j,r⟩

variable {m t n k x j r l i a b d e u v : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}
  {z y w : Mark}

def Mark.holds (z : Mark) (c : Fin n → Bool) :=
  z.base ≤ key c ∧
  (z.j ≠ 0 → key c < z.base+2^z.k →
     forward ((List.ofFn c).take z.k).tail z.j z.r)

def Reach (m t : ℕ) (z y : Mark) := ∀ (c : Fin (2*m) → Bool) (g : Fin (2*m) → ℕ),
  valid m 0 c g → Least c → ¬HitTarget t g → z.holds c → y.holds c

theorem Reach.next (p : Reach m t z y) (q : Reach m t y w) : Reach m t z w :=
  fun _ _ h can no a => q _ _ h can no (p _ _ h can no a)

theorem bare_iff : (plain x).holds c ↔ x ≤ key c := by simp [Mark.holds,plain]

theorem Reach.proves (p : Reach m t (plain u) (plain v)) : Range m t u v := by
  intro col gap h can lo hi
  by_contra no
  exact hi.not_ge (bare_iff.mp (p col gap h can no (bare_iff.mpr lo)))

theorem Range.reach (p : Range m t u v) : Reach m t (plain u) (plain v) := by
  intro col gap h can no lo
  exact bare_iff.mpr (Nat.le_of_not_lt (fun lt => no (p col gap h can (bare_iff.mp lo) lt)))

theorem stop_eq (k x : ℕ) : lower k x+2^k = upper k x := by
  simp [lower,upper,Nat.shiftLeft_eq,Nat.add_mul]

theorem enter_iff :
    (enter k x j r).holds c ↔ lower k x ≤ key c ∧
      (j ≠ 0 → key c < upper k x → forward ((List.ofFn c).take k).tail j r) := by
  by_cases h : j = 0
  · simp [enter,h,bare_iff]
  simp [enter,h,Mark.holds,stop_eq]

theorem residual {s : List Bool} (hs : List.ofFn c = true :: (s ++ word (n-k) x))
    (h : s.count false + s.count true + 1 = k) :
    ((List.ofFn c).take k).tail = s := by
  have eq := bool_counts s
  rw [hs,show k = s.length+1 by omega]
  simp

theorem next_mark (hm : 0 < m) (hk : 1 ≤ k) (sz : k ≤ 2*m)
    (ab : a+b+1=k) (bw : b+1+weight (2*m-k) x=m)
    (initial : j=0 → r=a)
    (final : (d=0 ∧ (l=0 ∧ i=b ∨ i=0 ∧ l=a)) ∨
      (d≠0 ∧ 1≤l ∧ 1≤i ∧ l+e=a+1 ∧ i+d=b+1))
    (pay : ∀ (s : List Bool) (col : Fin (2*m) → Bool) (gap : Fin (2*m) → ℕ),
      valid m 0 col gap → List.ofFn col = true :: (s ++ word (2*m-k) x) →
      s.count false = a → s.count true = b → forward s j r → backward s l i → HitTarget t gap) :
    Reach m t (enter k x j r) (leave k x d e) := by
  intro col gap val can no hi
  obtain ⟨lo,w⟩ := enter_iff.mp hi
  by_cases q : key col < upper k x
  · obtain ⟨s,eq,h,g⟩ := reserved hm hk sz val can lo q
    have ha : s.count false = a := by omega
    have hb : s.count true = b := by omega
    have sub : forward s j r := by
      by_cases z : j=0
      · rw [initial z,z,← ha]
        exact forward_start s
      simpa only [residual eq g] using w z q
    have bad : ¬ backward s l i := fun a' => no (pay s col gap val eq ha hb sub a')
    rcases final with ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨d0,hl,hi,ar,bj⟩
    · exact (bad (hb ▸ backward_start s)).elim
    · apply False.elim; apply bad
      simp [backward,Projection.zeros,Projection.ones,List.replicate_sublist_iff,ha]
    rw [leave,ite_eq_right d0]
    refine ⟨lo,fun _ _ => ?_⟩
    change forward ((List.ofFn col).take k).tail d e
    rw [residual eq g]
    exact next_forward ha.symm hb.symm bad ar bj hl hi
  unfold leave
  split
  · exact bare_iff.mpr (Nat.le_of_not_lt q)
  exact ⟨lo,fun _ h => (q (by simpa only [stop_eq] using h)).elim⟩

end SquareFold.Lane
