module

public import CubicHP.FrontierGraph

/-! One 256-bit field per suffix. The source supplies all heights up
to its credit. The target requests just the height of its claim. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Packed

def hit (m i v : ℕ) := m.testBit (256*i+v)
def low (v : ℕ) := (1 <<< (v+1))-1
def fill (i v : ℕ) := low v <<< (256*i)
def ask (i v : ℕ) := 1 <<< (256*i+v)

def fan : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => let p := fan n m; p ||| (p <<< (256*2^n))

def pass (want got g l : ℕ) : Bool :=
  (want &&& (fan 7 (low l) ||| ((got <<< l) >>> g))) == want

variable {m i j u v g l q : ℕ}

theorem hit_fill (a : v < 256) (b : u < 256) (e : hit (fill j u) i v) :
    i = j ∧ v ≤ u := by
  rw [hit,fill,Nat.testBit_shiftLeft] at e
  simp only [low,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one] at e
  omega

theorem hit_ask (i v : ℕ) : hit (ask i v) i v := by
  simp [hit,ask,Nat.shiftLeft_eq]

theorem hit_or {n : ℕ} : hit (m ||| n) i v ↔ hit m i v ∨ hit n i v := by
  simp [hit,Nat.testBit_or]

theorem hit_fan (a : v < 256) (e : hit (fan q (low u)) i v) :
    v ≤ u := by
  induction q generalizing i with
  | zero =>
    simp only [fan,hit,low,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at e
    omega
  | succ n ih =>
    rw [fan,hit_or] at e
    rcases e with e|e
    · exact ih e
    simp only [hit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
    apply ih (i := i-2^n)
    unfold hit
    rw [show 256*(i-2^n)+v = 256*i+v-256*2^n by omega]
    exact e.2

theorem passed {w : ℕ} (ok : pass w m g l) (a : v < 128) (b : g < 128)
    (t : hit w i v) (h : l < v) : hit m i (v+g-l) := by
  have e : w &&& (fan 7 (low l) ||| ((m <<< l) >>> g)) = w := eq_of_beq ok
  have d := congrArg (fun p : ℕ => hit p i v) e
  simp only [hit,Nat.testBit_and,Nat.testBit_or] at d
  unfold hit at t
  simp only [t,Bool.true_and,Bool.or_eq_true] at d
  rcases d with f|f
  · exact False.elim (h.not_ge (hit_fan (by omega : v < 256) (u := l) f))
  simp only [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Bool.and_eq_true] at f
  unfold hit
  rw [show 256*i+(v+g-l) = g+(256*i+v)-l by omega]
  exact f.2

/-- Raising a mask with no credits above 127 by at most 127 positions
cannot let a claim spill into the next field. -/
theorem raised (safe : ∀ a b, b < 256 → hit m a b → b < 128)
    (a : v < 256) (b : g < 128) (t : hit (m <<< g) i v) :
    g ≤ v ∧ hit m i (v-g) := by
  simp only [hit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at t
  have le : g ≤ v := by
    by_contra! r
    have e : hit m (i-1) (256+v-g) := by
      unfold hit
      rw [show 256*(i-1)+(256+v-g) = 256*i+v-g by omega]
      exact t.2
    have := safe _ _ (by omega) e
    omega
  refine ⟨le,?_⟩
  unfold hit
  rw [show 256*i+(v-g) = 256*i+v-g by omega]
  exact t.2

end CubicHP.Ratio.Frontier.Packed
