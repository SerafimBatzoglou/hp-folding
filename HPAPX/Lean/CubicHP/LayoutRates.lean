module

public import CubicHP.LayoutPrice

/-! Summing the gate count on a tape prefix and on a complete machine layer. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ} {X : Type}

structure Rates where
  q : ℕ
  b : ℕ
  e : ℕ
  qp : 0 < q
  bp : 0 < b

def Rates.cell (p : Rates) (n i : ℕ) := p.b + if i = n then p.e else 0

structure Prices (p : Rates) (f : Pin M n → Expr X) : Prop where
  states : ∀ q, (f (.inl q)).cost = p.q
  cells : ∀ (i : Cell n) s, (f (.inr (i,s))).cost = p.cell n i.val

def first : Rates := ⟨1,1,0,by decide,by decide⟩
def later : Rates := ⟨state E,plain E,extra E,by unfold state; omega,by unfold plain; omega⟩

theorem prices_initial {m : ℕ} (x : Fin m) (p : Pattern m) :
    Prices first (initial M (n := n) x p) :=
  ⟨fun _ => initial_price _ _ _,fun i s => by simp [initial_price,first,Rates.cell]⟩

theorem prices_later : Prices (later E) (E.next (n := n)) :=
  ⟨state_price E,cell_price E⟩

def columns (M : Computer) (l : List (Cell n)) : List (Pin M n) :=
  (l.product symbols).map Sum.inr

theorem columns_cons (i : Cell n) (l : List (Cell n)) :
    columns M (i::l) =
      .inr (i,none) :: .inr (i,some false) :: .inr (i,some true) :: columns M l := rfl

theorem columns_append (l r : List (Cell n)) :
    columns M (l ++ r) = columns M l ++ columns M r := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,columns_cons,columns_cons,ih]; rfl

variable {p : Rates} {f : Pin M n → Expr X}

theorem Prices.prefix (h : Prices p f) (l : List ↥M.S) :
    price f (l.map Sum.inl) = l.length*p.q := by
  induction l with
  | nil => simp [price]
  | cons q l ih =>
    change (f (.inl q)).cost + price f (l.map Sum.inl) = _
    rw [h.states,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem Prices.region (h : Prices p f) (l : List (Cell n)) (d : l.Nodup) :
    price f (columns M l) = 3 * (l.length*p.b + if head n ∈ l then p.e else 0) := by
  induction l with
  | nil => change 0 = _; simp
  | cons i l ih =>
    rw [columns_cons]
    change (f (.inr (i,none))).cost + ((f (.inr (i,some false))).cost +
      ((f (.inr (i,some true))).cost + price f (columns M l))) = _
    rw [h.cells,h.cells,h.cells,ih d.of_cons,List.length_cons,Nat.succ_mul l.length]
    have eq : i.val = n ↔ head n = i := by
      change i.val = (head n).val ↔ _
      rw [Fin.val_inj,eq_comm]
    by_cases e : head n = i
    · simp only [Rates.cell,eq,List.mem_cons,e,d.notMem,or_false,ite_true,ite_false]
      omega
    · simp only [Rates.cell,eq,List.mem_cons,e,false_or,ite_false]
      omega

def total (p : Rates) (n : ℕ) :=
  E.states.length*p.q + 3*((2*n+1)*p.b + p.e)

theorem price_add {A : Type} (g : A → Expr X) (l r : List A) :
    price g (l ++ r) = price g l + price g r := by simp [price]

theorem Prices.whole (h : Prices p f) : price f (E.pins n) = total E p n := by
  change price f (E.states.map Sum.inl ++ columns M (List.finRange _)) = _
  rw [price_add,h.prefix,h.region _ (List.nodup_finRange _)]
  simp [total]

end CubicHP.Wires.Layout
