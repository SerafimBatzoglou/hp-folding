module

public import CubicHP.Word

/-! Comparison slots. Each test of two bits uses one of two data roles.
    The spelling does not carry the role or an externally visible label. -/
@[expose] public section
namespace CubicHP

inductive Side
  | AB | BC
  deriving DecidableEq, Repr

structure Request where
  side : Side
  x : Bool
  y : Bool
  deriving DecidableEq, Repr

def dataHit (e : Request) (k : Fin 6) : Bool :=
  match e.side with
  | .AB => k.val == e.x.toNat || k.val == 2 + e.y.toNat
  | .BC => k.val == 2 + (!e.x).toNat || k.val == 4 + e.y.toNat

def supplyHit (a c : Bool) (k : Fin 6) : Bool :=
  k.val == a.toNat || k.val == 2 || k.val == 3 || k.val == 4 + c.toNat

def Partition (a c : Bool) (p q : Request) :=
  ∀ k, (dataHit p k).toNat + (dataHit q k).toNat = (supplyHit a c k).toNat

def Aligned (a c : Bool) (p q : Request) :=
  p.side = .AB ∧ q.side = .BC ∧ p.x = a ∧ p.y = q.x ∧ q.y = c

/-- All six slots agree exactly in the two possible data orders. -/
theorem slots_iff (a c : Bool) (p q : Request) :
    Partition a c p q ↔ Aligned a c p q ∨ Aligned a c q p := by
  rcases p with ⟨s,x,y⟩
  rcases q with ⟨t,u,v⟩
  unfold Partition Aligned
  cases s <;> cases t <;> revert a c x y u v <;> decide

structure Gate where
  width : ℕ
  hit : Bool
  deriving DecidableEq, Repr

def preamble : List Gate := [⟨0,false⟩,⟨0,false⟩,⟨2,false⟩,⟨0,false⟩]

abbrev Name (M w : ℕ) := Fin M → Fin w → Bool

def packet {w : ℕ} (hit : Fin w → Fin 6 → Bool) :=
  preamble ++ (List.finRange w).flatMap (fun i =>
    List.ofFn fun j : Fin 6 => Gate.mk 2 (hit i j))

def schedule {M w : ℕ} (hit : Fin M → Fin w → Fin 6 → Bool) :=
  (List.finRange M).flatMap fun i => packet (hit i)

def K (w : ℕ) := 4+6*w

private theorem flat_length {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = k*l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem packet_length {w : ℕ} (hit : Fin w → Fin 6 → Bool) : (packet hit).length = K w := by
  unfold packet
  rw [List.length_append,flat_length _ _ 6 (by simp), List.length_finRange]
  rfl

theorem schedule_length {M w : ℕ} (hit : Fin M → Fin w → Fin 6 → Bool) :
    (schedule hit).length = K w * M := by
  unfold schedule
  rw [flat_length _ _ (K w) (fun i => packet_length (hit i)), List.length_finRange]

/-- Traverse the interior of a supply interval once in each direction
    and once more forward. The two single dimers are its reversals. -/
def passes (l : List ℕ) := l ++ [1] ++ l.reverse ++ [1] ++ l

def supplyAux (acc : List ℕ) : List Gate → List ℕ
  | [] => passes acc.reverse
  | g::gs => if g.hit then passes acc.reverse ++ 2 :: supplyAux [] gs
             else supplyAux (g.width::acc) gs

variable {M w : ℕ}

def data (s : Side) (x y : Name M w) : Strand :=
  ⟨false,(schedule fun i j k => dataHit ⟨s,x i j,y i j⟩ k).map
    (fun g => if g.hit then 4 else g.width)⟩

def supply (x z : Name M w) : Strand :=
  ⟨false, supplyAux [] (schedule fun i j k => supplyHit (x i j) (z i j) k)⟩

def idle (M w : ℕ) : Strand :=
  ⟨true,(schedule fun (_ : Fin M) (_ : Fin w) _ => false).map Gate.width⟩

theorem supplyAux_length (acc : List ℕ) (gs : List Gate) :
    (supplyAux acc gs).length = 3 * (acc.length + gs.length) + 2 := by
  induction gs generalizing acc with
  | nil => simp [supplyAux,passes]; omega
  | cons g gs ih =>
    rw [supplyAux]
    split <;> simp only [passes,List.length_append,List.length_reverse,List.length_cons,
      List.length_nil,ih] <;> omega

theorem data_length (s : Side) (x y : Name M w) :
    (data s x y).gates.length = K w * M := by simp [data,schedule_length]

theorem supply_length (x z : Name M w) :
    (supply x z).gates.length + 1 = 3 * (K w * M + 1) := by
  simp only [supply,supplyAux_length, List.length_nil,schedule_length]
  omega

theorem idle_length (M w : ℕ) :
    (idle M w).gates.length = K w*M := by simp [idle,schedule_length]

end CubicHP
