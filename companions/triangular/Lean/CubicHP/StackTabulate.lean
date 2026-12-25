module

public import CubicHP.StackLookup

/-! A count and one valid-index algorithm suffice to materialize an entire binary table. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial
variable {U V R : Type} {k : U → R} {x : U → Tape} {l : U → List Tape}

abbrev Point (l : U → List Tape) := (u : U) × Fin (l u).length

def Reads (k : U → R) (x : U → Tape) (l : U → List Tape) :=
  Fast (fun v : Point l => k v.1) (fun v => pairBits (x v.1) (unary v.2.val))
    (fun v => (l v.1).get v.2)

theorem Table.reads (h : Table k x l) : Reads k x l := by
  let inpt := fun v : Point l => pairBits (x v.1) (unary v.2.val)
  have g := Fast.refl (fun v : Point l => k v.1) inpt
  have a : Table (fun v : Point l => k v.1) inpt (fun v => l v.1) :=
    g.first.trans (h.pull Sigma.fst)
  apply (a.read (j := fun v : Point l => v.2.val) g.second).congr
  intro v
  simp [v.2.isLt]

theorem Reads.space (h : Reads k x l) (a : Count k x (fun u => (l u).length)) :
    Bounds k x (fun u => (records (l u)).length) := by
  intro r
  obtain ⟨P,e⟩ := Fast.size h r
  obtain ⟨Q,f⟩ := a.bound r
  let w := P.comp (C 2 * X + C 1 + Q)
  refine ⟨Q * (C 2 * w + C 1),fun u key => ?_⟩
  simp only [eval_mul,eval_add,eval_C]
  apply le_trans (records_bound _ (w.eval (x u).length) _)
    (Nat.mul_le_mul_right _ (f u key))
  intro y hy
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
  subst y
  apply (e ⟨u,i⟩ key).trans
  unfold w
  rw [eval_comp]
  apply eval_mono_nat
  simp only [eval_add,eval_mul,eval_C,eval_X,pairBits_length,unary_length]
  have := f u key
  dsimp only at this
  omega

theorem Reads.fetch (h : Reads k x l) (f : V → U) {z : V → Tape} {i : V → ℕ}
    (a : Fast (fun v => k (f v)) z (fun v => x (f v)))
    (b : Count (fun v => k (f v)) z i) (ok : ∀ v, i v < (l (f v)).length) :
    Fast (fun v => k (f v)) z (fun v => (l (f v))[i v]'(ok v)) :=
  (a.pair b).trans (Fast.pull h (fun v => ⟨f v,⟨i v,ok v⟩⟩))

theorem Reads.tabulate (h : Reads k x l) (a : Count k x (fun u => (l u).length)) :
    Table k x l := by
  let n := fun u => (l u).length
  let s := fun u i => records ((l u).take i)
  have base : Fast k x (fun u => s u 0) := Fast.const k x []
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := h.space a r
    refine ⟨P,fun u key i _ => ?_⟩
    apply le_trans _ (e u key)
    have E := records_append ((l u).take i) ((l u).drop i)
    rw [List.take_append_drop] at E
    dsimp only [s]
    rw [E,List.length_append]
    exact Nat.le_add_right _ _
  have step : Advance k x n s := by
    have j := Advance.index k x n s
    have g := Advance.source k x n s
    have y := Advance.state k x n s
    apply (j.succ.le (a.atStep (s := s) n)).branch
    · let D := {v : Visit n // decide (v.2.val+1 ≤ n v.1) = true}
      have lt (v : D) : v.val.2.val < (l v.val.1).length := of_decide_eq_true v.property
      have read := h.fetch (fun v : D => v.val.1) (g.pull Subtype.val) (j.pull Subtype.val) lt
      apply ((y.pull (fun v : D => v.val)).append (read.pair (Fast.const _ _ []))).congr
      intro v
      simp only [s,List.take_add_one,List.getElem?_eq_getElem (lt v),Option.toList_some,
        records_append,records]
    · apply (y.pull Subtype.val).congr
      intro v
      have le : (l v.val.1).length ≤ v.val.2.val :=
        Nat.le_of_not_gt (of_decide_eq_false v.property)
      simp only [s,List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _))]
  apply Table.make a
  apply (Fast.fold a base bound step).congr
  intro u
  simp [s]

end CubicHP.Machine.Stack
