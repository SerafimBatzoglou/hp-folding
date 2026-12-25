module
public import TriAPX.FirstTime

/-! A table of the greedy prefix contains just the numerical indices
of the tiles already chosen. Reading an unfilled slot returns index zero. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
open NPComplete.CookLevin

def chosen (h t : ℕ) := List.ofFn fun i : Fin t => unary (serial (book h t i.val))

def candidate (h t : ℕ) :=
  Code.first (Fresh ((range t).image (book h t)))

theorem chosen_next (h t : ℕ) :
    chosen h (t+1) = chosen h t ++ [unary (serial (candidate h t))] := by
  unfold chosen
  rw [List.ofFn_succ',List.concat_eq_append]
  simp only [book,Fin.val_castSucc,Fin.val_last,ite_true]
  congr 2
  funext i
  rw [ite_eq_right i.isLt.ne]

theorem default_serial (h t i : ℕ) (e : t ≤ i) : serial (book h t i) = 0 := by
  induction t with
  | zero => simp [serial_sum,book]
  | succ t ih =>
    rw [book]
    simp only [ite_eq_right (show i ≠ t by omega)]
    exact ih (by omega)

theorem chosen_read (h t i : ℕ) :
    (chosen h t)[i]?.getD [] = unary (serial (book h t i)) := by
  rw [chosen,List.getElem?_ofFn]
  split
  · rfl
  rename_i p
  rw [default_serial _ _ _ (by omega)]
  rfl

theorem chosen_size (h t n : ℕ) (e : t ≤ n) :
    (tableBits (chosen h t)).length ≤ 2*n+1+n*(2*q^h+1) := by
  have b := records_bound (chosen h t) (q^h) (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [unary_length]
    exact (serial_bound _).le)
  have c : (chosen h t).length = t := List.length_ofFn
  rw [tableBits,pairBits_length,unary_length,c]
  rw [c] at b
  exact Nat.add_le_add (by omega) (b.trans (Nat.mul_le_mul_right _ e))

variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}
variable {m : U → ℕ}

theorem bookAt (h : Table k x (fun u => chosen (n u) (m u))) (b : Count k x i) :
    Count k x (fun u => serial (book (n u) (m u) (i u))) :=
  (h.read b).congr fun _ => chosen_read _ _ _

theorem ShortLength.next (h : ShortLength k x n)
    (t : Table k x (fun u => chosen (n u) (m u))) (b : Count k x m)
    (e : ∀ u, m u < 2^n u) : Count k x (fun u => serial (candidate (n u) (m u))) := by
  apply h.first (fun u => Fresh ((range (m u)).image (book (n u) (m u))))
  · exact fun u => extendible _ (lt_of_le_of_lt card_image_le (by rw [card_range]; exact e u))
  intro W f z v src idx
  have old := Table.trans src (t.pull f)
  have test := Check.interval (Pins.count_from b src)
    (fun w j => Apart (book (n (f w)) (m (f w)) j) (v w)) (by
      intro V g y j s c
      have d := Pins.count_from idx s
      have r := bookAt (n := fun a => n (f (g a))) (m := fun a => m (f (g a)))
        (Table.trans s (old.pull g)) c
      exact ((h.pull src).pull s).apart
        (v := fun a => book (n (f (g a))) (m (f (g a))) (j a).val)
        (w := fun a => v (g a)) r d)
  exact test.iff fun w => by simp [Fresh]

end TriAPX.Program
