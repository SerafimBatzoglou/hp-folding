module

public import SquareFold.PartialStep

/-! Interpret a successful path test with partial unit labels. -/
@[expose] public section
namespace SquareFold.Circle.Partial

variable {n m j : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ} {s : Info n}

def pathOK (s : Info n) (c : Fin n → Bool) (a : Fin n) :
    Fin n → Fin n → Bool → List (Step n) → Bool
  | _,_,_,[] => true
  | i,k,f,w::ws => passes s c a i k f w &&
      pathOK s c a w.x w.y (exits s i k f w) ws

def pay (s : Info n) : Fin n → Fin n → List (Step n) → ℕ
  | _,_,[] => 0
  | i,k,w::ws => extra s i k w + s.credit w.x w.y + pay s w.x w.y ws

theorem path_sound (v : valid m j c g) (t : s.fits g) {a i k : Fin n}
    {f : Bool} {r : Mask} (free : Free f r) {ws : List (Step n)}
    (ok : pathOK s c a i k f ws = true) :
    check (dist g a) i k r (ws.map Step.move) = true ∧
      pay s i k ws ≤ price (dist g a) i k (ws.map Step.move) := by
  induction ws generalizing i k f r with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons w ws ih =>
    rw [pathOK,Bool.and_eq_true] at ok
    obtain ⟨test,clear,bonus⟩ := transition v t free ok.1
    obtain ⟨ck,le⟩ := ih clear ok.2
    rw [List.map_cons,check,Bool.and_eq_true,decide_eq_true_eq,pay,price]
    exact ⟨⟨test,ck⟩,Nat.add_le_add bonus le⟩

structure Path (n : ℕ) where
  a : Fin n
  b : Fin n
  head : Step n
  rest : List (Step n)
deriving Repr

def Path.plan (p : Path n) : Plan n :=
  ⟨p.a,p.b,p.head.move,p.rest.map Step.move⟩

def Path.value (p : Path n) (s : Info n) :=
  pay s p.a p.b (p.head::p.rest) + s.credit p.b p.a

def Path.test (p : Path n) (s : Info n) (c : Fin n → Bool) : Bool :=
  pathOK s c p.a p.a p.b true (p.head::p.rest)

theorem Path.validated (v : valid m j c g) (t : s.fits g) {p : Path n}
    (ok : p.test s c = true) :
    p.plan.accepts g = true ∧ p.value s ≤ p.plan.value g := by
  have free : Free true fresh := fun _ => ⟨trivial,trivial⟩
  obtain ⟨ck,le⟩ := path_sound v t free ok
  rw [Path.test,pathOK,Bool.and_eq_true,passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  have opp := ok.1.1.2.2.2.1
  have odd := (arc_parity v p.a p.b).not.mpr opp
  have ne : p.b ≠ p.a := fun e => opp (congrArg c e.symm)
  rw [Plan.accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨show dist g p.a p.b % 2 = 1 by omega,ck⟩,
    Nat.add_le_add le (credit_le v.2.2.1 t (dist_pos v.2.2.1 ne))⟩

end SquareFold.Circle.Partial
