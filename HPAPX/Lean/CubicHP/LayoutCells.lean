module

public import CubicHP.LayoutStates

/-! Address of a cell pin from the preceding cells and the head correction. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ} {X : Type}
  {p : Rates} {f : Pin M n → Expr X}

theorem cell_split (i : Cell n) :
    ∃ l r, List.finRange (2*n+1) = l ++ i::r ∧ l.length = i.val ∧ l.Nodup ∧
      (head n ∈ l ↔ n < i.val) ∧ i ∉ r := by
  let u := List.finRange (2*n+1)
  have lt : i.val < u.length := by simpa only [u,List.length_finRange] using i.isLt
  have e := List.take_append_drop i.val u
  rw [List.drop_eq_getElem_cons lt] at e
  have eq : u[i.val] = i := by simp [u]
  rw [eq] at e
  have d : (u.take i.val ++ i :: u.drop (i.val+1)).Nodup :=
    e.symm ▸ (show u.Nodup from List.nodup_finRange _)
  obtain ⟨a,b,_⟩ := List.nodup_append.mp d
  refine ⟨_,_,e.symm,by rw [List.length_take,min_eq_left lt.le],a,?_,b.notMem⟩
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,h⟩
    have t := congrArg Fin.val h
    simp [u,head] at t
    omega
  · intro h
    exact ⟨n,lt_min h (h.trans lt),by simp [u,head]⟩

def order : Symbol → ℕ
  | none => 1
  | some false => 2
  | some true => 3

def prior (p : Rates) (n i : ℕ) :=
  E.states.length*p.q + 3*(i*p.b + if n < i then p.e else 0)

theorem Prices.in_column (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ)
    (i : Cell n) (r : List (Cell n)) (hr : i ∉ r) (s : Symbol) :
    (layer f (columns M (i::r)) m ρ δ).locations (.inr (i,s)) =
      m + order s * p.cell n i.val - 1 := by
  have e : (Sum.inr (i,s) : Pin M n) ∉ columns M r := by simp [columns,hr]
  have pos (t : Symbol) : 0 < (f (.inr (i,t))).cost := by
    rw [h.cells]
    exact p.bp.trans_le (Nat.le_add_right _ _)
  rw [columns_cons]
  simp only [layer,untouched _ _ _ _ _ _ e,expr_size,final_slot _ _ _ (pos _),h.cells]
  rcases s with _|(_|_) <;> simp [order] <;> omega

theorem Prices.cell_slot (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ)
    (i : Cell n) (s : Symbol) :
    (layer f (E.pins n) m ρ δ).locations (.inr (i,s)) =
      m + prior E p n i.val + order s * p.cell n i.val - 1 := by
  obtain ⟨l,r,e,a,d,b,t⟩ := cell_split i
  change (layer f (E.states.map Sum.inl ++ columns M (List.finRange _)) m ρ δ).locations _ = _
  rw [e,columns_append,layer_append]
  dsimp only
  rw [layer_append]
  dsimp only
  rw [h.in_column _ _ _ _ _ t,h.prefix,h.region _ d,a]
  simp only [prior,b,Nat.add_assoc]

end CubicHP.Wires.Layout
