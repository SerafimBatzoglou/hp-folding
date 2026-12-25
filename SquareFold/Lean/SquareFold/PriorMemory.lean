module

public import SquareFold.PriorFree

/-! A gain requiring a preceding double can only arise at rank at
least two against a late slot with no preceding singleton. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

theorem closed_windows (R : ReadingZ) :
    Alignment.Closed (fun a b => (b,a) ∈ windows R) R.cells := by
  have s := closed_prev_pairs R.cells
  have h : (windows R ++ windows R).IsChain (fun a b => (b.1,a.1) ∈ windows R) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y U V e
    have g := List.isChain_iff_forall_rel_of_append_cons_cons.mp s e
    change x.1 = y.2 at g
    rw [g]
    have i : y ∈ windows R ++ windows R := by rw [e]; simp
    exact (List.mem_append.mp i).elim id id
  have z : ((windows R ++ windows R).map Prod.fst).IsChain (fun a b => (b,a) ∈ windows R) :=
    by rw [List.isChain_map]; exact h
  rwa [List.map_append,now] at z

def Needs (g : Gains) (m : Offer) :=
  0 < g m ∧ (m.singleton = true ∨ 1 < g m)

def Supports (g : Gains) (p q : Option Offer) : Prop :=
  ∀ m, q = some m → Needs g m → ∃ a, p = some a ∧ a.centerLeft = m.centerLeft ∧ a.singleton = false

theorem high_prize (S T : Finset ℤ) (U : ReadingZ) (x y : Window)
    (a : 0 < prize S T U x y) (b : oneY U y.1 = 1 ∨ 1 < prize S T U x y) :
    1 < x.1.slot.rank ∧ oneY U y.2 = 0 := by
  have u := binary U y.1
  have v := binary U y.2
  have w := double_bounds U y.1
  have z : twoY U y.1 + oneY U y.1 ≤ 1 := by
    rw [twoY,sub_add_cancel]
    unfold countMark
    split <;> decide
  unfold prize early weight at a b
  split_ifs at a b <;> omega

theorem needs_late {S T : Finset ℤ} {R U : ReadingZ} {x y : Window} {z : ℤ}
    (a : Unique R) (b : Unique U) (i : x ∈ windows R) (j : y ∈ windows U)
    (e : y.1.slot.partner = some z) (q : 0 < award S T R U x.1.slot.center z)
    (n : U.single z = true ∨ 1 < award S T R U x.1.slot.center z) :
    1 < x.1.slot.rank ∧ oneY U y.2 = 0 := by
  rw [award_eq a b i j e] at q n
  apply high_prize S T U x y q
  exact n.imp_left fun t => by simp [oneY,Reading.tag,stamp,e,zeroOpt,isOne,t]

theorem prior_ranks {c t l r : CellZ} {u : Bool} (p : Progress l c) (q : Progress r t)
    (a : 1 < c.slot.rank) (b : supplies u c.slot.rank t.slot.rank) :
    0 < l.slot.rank ∧ 0 < r.slot.rank ∧ supplies u l.slot.rank r.slot.rank := by
  rcases p with p|⟨p,_⟩ <;> rcases q with q|⟨q,_⟩ <;>
    cases u <;> simp [supplies] at b ⊢ <;> omega

theorem prior_offer {R U : ReadingZ} {l r : CellZ} {u v : Bool}
    (p : 0 < l.slot.rank) (q : 0 < r.slot.rank)
    (z : if v then supplies u l.slot.rank r.slot.rank ∧ oneY U r = 0
      else ¬ supplies u l.slot.rank r.slot.rank ∧ oneY R l = 0) :
    ∃ a, emit R.single U.single u l r = some a ∧ a.centerLeft = v ∧ a.singleton = false := by
  cases l with
  | plain => exact (lt_irrefl _ p).elim
  | marked x t i =>
    cases r with
    | plain => exact (lt_irrefl _ q).elim
    | marked y w j =>
      cases v <;> simp only [Bool.false_eq_true,↓reduceIte,Cell.slot] at z
      · rw [emit,ite_eq_right z.1]
        refine ⟨_,rfl,rfl,?_⟩
        have a := z.2
        change R.single t = false
        by_contra! e
        simp [oneY,Reading.tag,stamp,Cell.slot,zeroOpt,isOne,e] at a
      rw [emit,ite_eq_left z.1]
      refine ⟨_,rfl,rfl,?_⟩
      have a := z.2
      change U.single w = false
      by_contra! e
      simp [oneY,Reading.tag,stamp,Cell.slot,zeroOpt,isOne,e] at a

end SquareFold.Prior
