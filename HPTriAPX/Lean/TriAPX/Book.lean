module
public import TriAPX.Conflicts

/-! A concrete search, with no choice of witnesses in the algorithm.
We only run these searches mathematically on logarithmic lengths. -/
@[expose] public section
namespace TriAPX.Code
open Finset

def enumerate (r : ℕ) : (n : ℕ) → List (Fin n → Fin r)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (List.finRange r).flatMap fun x =>
      (enumerate r n).map fun f => Fin.cons (α := fun _ => Fin r) x f

theorem complete {r n : ℕ} (x : Fin n → Fin r) : x ∈ enumerate r n := by
  induction n with
  | zero =>
    rw [enumerate,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [enumerate,List.mem_flatMap]
    exact ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨Fin.tail x,ih _,Fin.cons_self_tail x⟩⟩

theorem enumerated_count (r n : ℕ) : (enumerate r n).length = r^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (l : List (Fin r)) :
        (l.flatMap fun x => (enumerate r n).map fun f =>
          Fin.cons (α := fun _ => Fin r) x f).length = l.length * r^n := by
      induction l with
      | nil => simp
      | cons a t h => rw [List.flatMap_cons,List.length_append,List.length_map,
          List.length_cons,h,ih,Nat.succ_mul,Nat.add_comm]
    rw [enumerate,eq,List.length_finRange,Nat.pow_succ',Nat.mul_comm]

variable {h n : ℕ}

def first (p : Tile h → Prop) [DecidablePred p] : Tile h :=
  ((enumerate q h).find? (fun x => decide (p x))).getD
    (fun _ => ⟨0,by unfold q; exact Nat.pow_pos (by decide)⟩)

theorem first_spec {p : Tile h → Prop} [DecidablePred p] (ok : ∃ x, p x) :
    p (first p) := by
  unfold first
  cases hit : (enumerate q h).find? (fun x => decide (p x)) with
  | none =>
    obtain ⟨x,hx⟩ := ok
    exact (List.find?_eq_none.mp hit x (complete x) (decide_eq_true hx)).elim
  | some x =>
    have val : decide (p x) = true := List.find?_some (p := fun y => decide (p y)) hit
    exact of_decide_eq_true val

def short (n : ℕ) : Tile n := first Pass

theorem short_spec (n : ℕ) : Sync (read (short n)) n := by
  rw [←pass_iff]
  obtain ⟨x,hx⟩ := available_tile n
  exact first_spec ⟨x,(mem_filter.mp hx).2⟩

def book (h : ℕ) : ℕ → ℕ → Tile h
  | 0 => fun _ _ => ⟨0,by unfold q; exact Nat.pow_pos (by decide)⟩
  | n+1 =>
    let old := book h n
    let next := first (Fresh ((range n).image old))
    fun i => if i = n then next else old i

def Separated (f : ℕ → Tile h) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < n → Apart (f i) (f j)

theorem book_spec (size : n ≤ 2^h) : Separated (book h n) n := by
  induction n with
  | zero => intro i j _ hj; omega
  | succ n ih =>
    have less : ((range n).image (book h n)).card < 2^h :=
      lt_of_le_of_lt card_image_le (by rw [card_range]; omega)
    have e := first_spec (extendible _ less)
    intro i j ij jn
    by_cases hi : j = n
    · subst j
      rw [book]
      simp only [ite_eq_right ij.ne,ite_true]
      exact e _ (mem_image_of_mem _ (mem_range.mpr ij))
    rw [book]
    simp only [ite_eq_right (show i ≠ n by omega),ite_eq_right hi]
    exact ih (by omega) i j ij (by omega)

end TriAPX.Code
