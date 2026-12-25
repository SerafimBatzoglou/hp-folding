module

public import HP3D.Fixed

/-! Cut at a fixed H count and leave the incomplete final block straight.
All sizes in this file count H residues, never the length of the P runs. -/
@[expose] public section
namespace HP3D
open FccHP Letter

def profit (a : Gaps) (p : Path) : ℤ :=
  23504 * (hits (body a) p : ℤ) - 3 * price a

structure Placed (w : Word) (p : Path) : Prop where
  span : p.length = w.length
  bridge : Bridge p

theorem line_placed (w : Word) : Placed w (List.replicate w.length up) :=
  ⟨List.length_replicate,vertical _⟩

theorem Placed.append {w v : Word} {p q : Path} (a : Placed w p) (b : Placed v q) :
    Placed (w ++ v) (p ++ q) :=
  ⟨by simp [a.span,b.span],a.bridge.append b.bridge⟩

theorem Placed.add {w v : Word} {p q : Path} (a : Placed w p) (b : Placed v q) :
    hits w p + hits v q ≤ hits (w ++ v) (p ++ q) :=
  join_hits a.span b.span (a.append b).bridge.toRoute

theorem profit_add {p q : Path} {a b : Gaps} (pa : Placed (body a) p)
    (pb : Placed (body b) q) :
    profit a p + profit b q + 4614 ≤ profit (a ++ b) (p ++ q) := by
  have := pa.add pb
  have := price_add a b
  unfold profit
  rw [body_add]
  omega

def stack (m : ℕ) (best : Gaps → Path) : ℕ → Gaps → Path
  | 0, a => List.replicate (body a).length up
  | n+1, a => best (a.take m) ++ stack m best n (a.drop m)

/-- The solver need only maximize the score within the bounded-run class. -/
def Selects (k m : ℕ) (best : Gaps → Path) :=
  ∀ a, a.length = m → Fits (body a) (budget k a) (best a) ∧ hits (body a) (best a) = value k a

theorem selectors (k m : ℕ) : ∃ best, Selects k m best := by
  choose best ok eq using attained k
  exact ⟨best, fun a _ => ⟨ok a,eq a⟩⟩

variable {k m : ℕ} {best : Gaps → Path}

theorem stack_valid (fixed : FixedBlock k m) (sel : Selects k m best)
    (n : ℕ) (a : Gaps) (len : n*m ≤ a.length) :
    Placed (body a) (stack m best n a) ∧
      4614 * (n:ℤ) - 88140 * ((a.length - n*m : ℕ) : ℤ) - 17628 ≤
      profit a (stack m best n a) := by
  induction n generalizing a with
  | zero =>
    rw [stack]
    refine ⟨line_placed _,?_⟩
    simp only [Nat.zero_mul,Nat.sub_zero,profit,price, Nat.cast_zero]
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨ok,amount⟩ := ih (a.drop m) (by rw [List.length_drop]; omega)
    have sz : (a.take m).length = m := by rw [List.length_take]; omega
    obtain ⟨fit,eq⟩ := sel _ sz
    have first : Placed (body (a.take m)) (best (a.take m)) := ⟨fit.span,fit.route⟩
    have prof : 0 ≤ profit (a.take m) (best (a.take m)) := by
      rw [profit,eq]
      exact fixed.2 _ sz
    have e := first.append ok
    have g := profit_add first ok
    rw [← body_add,List.take_append_drop] at e
    rw [List.take_append_drop] at g
    rw [List.length_drop] at amount
    rw [stack]
    refine ⟨e,?_⟩
    rw [Nat.succ_mul]
    omega

def threshold (m : ℕ) := (20*m+4)*m

def largePath (m : ℕ) (best : Gaps → Path) (a : Gaps) :=
  stack m best (a.length / m) a

theorem large_valid (fixed : FixedBlock k m) (sel : Selects k m best)
    (a : Gaps) (h : threshold m ≤ a.length) :
    Placed (body a) (largePath m best a) ∧ 0 ≤ profit a (largePath m best a) := by
  have pos := fixed.1
  have num : 20*m+4 ≤ a.length / m := (Nat.le_div_iff_mul_le pos).mpr h
  have left : a.length - a.length / m * m < m := by
    have eq := Nat.mod_add_div a.length m
    rw [Nat.mul_comm m] at eq
    have := Nat.mod_lt a.length pos
    omega
  obtain ⟨ok,profit'⟩ := stack_valid fixed sel (a.length / m) a (Nat.div_mul_le_self _ _)
  exact ⟨ok, le_trans (by omega) profit'⟩

end HP3D
