module

public import SquareFold.LaneShift

/-! Convert the single-copy masks at each leaf to a two-copy check.
The fields may have different periods and different numbers of rungs. -/
@[expose] public section
namespace SquareFold.Lane
open Circle Circle.Partial

def repeatMask (m x : ℕ) := x ||| (x <<< m)

theorem repeated {m x j : ℕ} {i : Fin m} (h : x < 2^m) (atj : Single.At i j) :
    Single.hits (repeatMask m x) (2^j) = x.testBit i.val := by
  rw [Single.bit_hit,repeatMask,Nat.testBit_or,Nat.testBit_shiftLeft]
  rcases atj with rfl|rfl
  · simp [not_le_of_gt i.isLt]
  have lo : m ≤ i.val+m := by omega
  have z := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) lo))
  simp [lo,z]

def color (m c : ℕ) : Fin m → Bool := fun i => c.testBit i.val

def marked (m s : ℕ) := (List.finRange m).filter (fun i => s.testBit i.val)
def info (m s l : ℕ) : Info m := ⟨marked m s,marked m l⟩

theorem marked_iff {m : ℕ} (i : Fin m) (s : ℕ) : i ∈ marked m s ↔ s.testBit i.val = true := by
  simp [marked]

theorem representation {c s l m : ℕ} (hc : c < 2^m) (hs : s < 2^m) (hl : l < 2^m) :
    Single.Masks (color m c) (info m s l)
      (repeatMask m c) (repeatMask m s) (repeatMask m l) := by
  refine ⟨fun _ _ e => repeated hc e,?_,?_⟩
  · intro i j hj
    rw [repeated hs hj]
    simp [info,marked_iff]
  intro i j hj
  rw [repeated hl hj]
  simp [info,marked_iff]

def duplicate (n k x : ℕ) := x ||| roll n x k
def power (n k : ℕ) := roll n (ones n) k

variable {n x k i c s l d t w u v m : ℕ}

theorem lengths (hk : fits n 6 k = true) :
    View n (power n k) (fun i => 2^(read k i)) := by
  obtain ⟨vk,b⟩ := fit_fields (by decide) hk
  apply (roll_ok (one_view n) vk (fun _ _ => by decide) b).map
  intro i _
  simp [Nat.shiftLeft_eq]

theorem repeat_ok (hk : fits n 6 k = true) (hx : fits n 64 x = true) :
    View n (duplicate n k x) (fun i => repeatMask (read k i) (read x i)) := by
  obtain ⟨vk,b⟩ := fit_fields (by decide) hk
  obtain ⟨vx,h⟩ := fit_fields (by decide) hx
  exact vx.bor (roll_ok vx vk h b)

def starts (n k u : ℕ) := gt n (power n k) (front n u)
def endpts (n k u : ℕ) := roll n (front n u) k

theorem coordinates (hk : fits n 6 k = true) (hu : fits n 116 u = true)
    (ha : fits n 64 (front n u) = true) :
    Flag n (starts n k u) (fun i => decide (first (read u i) < 2^(read k i))) ∧
    View n (endpts n k u) (fun i => first (read u i)*2^(read k i)) := by
  obtain ⟨vk,b⟩ := fit_fields (by decide) hk
  have a := (fit_narrow hu).front_ok
  have small (i : ℕ) (h : i < n) : 2^(read k i) < T := by
    have lim : read k i < 64 := b i h
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show read k i < 120 by omega)
  refine ⟨gt_flag (lengths hk) a.view small a.bound,?_⟩
  have lim (i : ℕ) (h : i < n) : first (read u i) < 2^64 := by
    rw [← a.view.get h]
    exact (fit_fields (by decide) ha).2 i h
  apply (roll_ok a.view vk lim b).map
  intro i _
  exact Nat.shiftLeft_eq _ _

def test (n d t k c s l w u v : ℕ) :=
  if fits n 6 k && fits n 64 c && fits n 64 s && fits n 64 l &&
      fits n 116 u && fits n 64 (front n u)
  then starts n k u &&& results n d t (duplicate n k c) (duplicate n k s)
    (duplicate n k l) w u v (endpts n k u)
  else 0

def PathFor (t m c s l : ℕ) := ∃ q : Path m, q.test (info m s l) (color m c) = true ∧
  t ≤ q.value (info m s l)

theorem result_le (hd : d ≤ 128) (hT : t ≤ T) (hi : i < n) :
    read (results n d t c s l w u v x) i ≤ 1 := by
  unfold results
  split
  · rename_i yes
    simp only [Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨⟨⟨ec,es⟩,el⟩,ew⟩,eu⟩,ev⟩,ea⟩ := yes
    have q := success_ok hd hT (fit_fields le_rfl ec).1 (fit_fields le_rfl es).1
      (fit_fields le_rfl el).1 (fit_fields le_rfl ew).1
      (fit_narrow eu) (fit_narrow ev) (fit_narrow ea)
    rw [q.view.get hi]
    exact bit_cost _
  simp

theorem test_ok (hd : d ≤ 128) (ht : 2 ≤ t) (hT : t ≤ T) (hi : i < n)
    (mc : read c i < 2^m) (ms : read s i < 2^m) (ml : read l i < 2^m)
    (e : read k i = m) (ok : read (test n d t k c s l w u v) i = 1) :
    PathFor t m (read c i) (read s i) (read l i) := by
  subst m
  rw [test] at ok
  split at ok
  · rename_i check
    simp only [Bool.and_eq_true] at check
    obtain ⟨⟨⟨⟨⟨hk,hc⟩,hs⟩,hl⟩,hu⟩,ha⟩ := check
    obtain ⟨root,anchor⟩ := coordinates hk hu ha
    rw [read_and,root.view.get hi] at ok
    have start : first (read u i) < 2^(read k i) := by
      by_contra bad
      simp [bad] at ok
    simp only [start,decide_true,Bool.toNat_true] at ok
    have g := representation mc ms ml
    rw [← (repeat_ok hk hc).get hi,← (repeat_ok hk hs).get hi,
      ← (repeat_ok hk hl).get hi] at g
    apply path_of_result (w := w) (v := v) hd ht hT hi g start (anchor.get hi)
    exact le_antisymm (result_le hd hT hi) (ok ▸ Nat.and_le_right)
  simp at ok

end SquareFold.Lane
