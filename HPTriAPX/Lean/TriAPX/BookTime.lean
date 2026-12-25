module
public import TriAPX.TileTable

/-! Bound the state of the entire greedy construction and compute all
three digits of an arbitrary synchronization label from n and i. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code
variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}

theorem ShortLength.table (h : ShortLength k x n) {m : U → ℕ}
    (b : Count k x m) (e : ∀ u, m u < 2^n u) :
    Table k x (fun u => chosen (n u) (m u)) := by
  let s := fun u j => tableBits (chosen (n u) j)
  apply Fast.fold (a := s) b
  · exact Table.nil k x
  · have c := Count.const k x 2
    have t := ((c.mul b).succ.add (b.mul (c.mul h.tiles).succ)).bound
    intro r
    obtain ⟨P,g⟩ := t r
    exact ⟨P,fun u w j d => (chosen_size (n u) j (m u) d).trans (g u w)⟩
  have src := Advance.source k x m s
  have old : Table (tag k m) (fun v => argument x s v.1 v.2.val)
      (fun v => chosen (n v.1) v.2.val) := Advance.state k x m s
  have a := (h.pull src).next old (Advance.index k x m s)
    (fun v => lt_of_le_of_lt (Nat.le_of_lt_succ v.2.isLt) (e v.1))
  exact Fast.congr (old.append (Table.single a)) fun v =>
    congrArg tableBits (chosen_next (n v.1) v.2.val).symm

theorem longDigit (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => (concat (book (Code.width (n u)) (n u)) (i u)).val) := by
  have h := ShortLength.ofCount a
  have g : ∀ u, 0 < Code.width (n u) := fun _ => Nat.succ_pos _
  have s := h.table a (fun _ => Nat.lt_log2_self)
  have c := b.div h.length g
  have d := b.modulo h.length g
  exact readAt (t := fun u => book (Code.width (n u)) (n u) (i u / Code.width (n u)))
    h.length d (bookAt (n := fun u => Code.width (n u)) (m := n) s c)

theorem shortDigit (a : Count k x n) (b : Count k x i) :
    Count k x (fun u => (Code.read (short (2*(32*Code.width (n u))))
      (i u % (2*(32*Code.width (n u))))).val) := by
  have h := ((ShortLength.ofCount a).stretch 32).stretch 2
  exact readAt (t := fun u => short (2*(32*Code.width (n u)))) h.length
    (b.modulo h.length (fun _ => by unfold Code.width; omega)) h.short

theorem labelTime (a : Count k x n) (b : Count k x i) (base : ℕ) :
    Count k x (fun u => Code.labels base (n u) (i u)) := by
  have d := (Count.const _ _ 32).mul (ShortLength.ofCount a).length
  have radix := Count.const k x q
  have high := (shortDigit a b).add (radix.mul (shortDigit a (b.add d)))
  exact (Count.const k x (base+1)).add ((longDigit a b).add (radix.mul high))

end TriAPX.Program
