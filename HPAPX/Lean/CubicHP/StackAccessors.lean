module

public import CubicHP.StackEntry

/-! Reduce both remaining emitted strings to indexed calls on the exact construction. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial Ratios

def bitAt (w : Tape) (i : ℕ) := decide (i < w.length) :: w[i]?.toList

def BitsAt {U R : Type} (k : U → R) (x y : U → Tape) :=
  Fast (fun z : U × ℕ => k z.1) (fun z => pairBits (x z.1) (unary z.2))
    (fun z => bitAt (y z.1) z.2)

variable {U R : Type} {k : U → R} {x y : U → Tape}

theorem BitsAt.gather (h : BitsAt k x y) (b : Bounds k x (fun u => (y u).length)) :
    Fast k x y := by
  let n := fun u => (y u).length
  let s := fun u i => pairBits (x u) ((y u).take i)
  have a : Fast k x (fun u => s u 0) := (Fast.refl k x).pair (Fast.const k x [])
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := b r
    refine ⟨C 2 * X + C 1 + P,fun u key j _ => ?_⟩
    simp only [s,pairBits_length,List.length_take,eval_add,eval_mul,eval_X,eval_C]
    exact Nat.add_le_add_left ((min_le_right _ _).trans (e u key)) _
  have step : Fast (tag k n) (fun v => s v.1 v.2.val)
      (fun v => tick (s v.1) (n v.1) v.2.val) := by
    let w := fun v : Visit n => (v.1,v.2.val)
    have r := Fast.refl (tag k n) (fun v => s v.1 v.2.val)
    have i : Count (tag k n) (fun v => s v.1 v.2.val) (fun v : Visit n => v.2.val) := by
      apply (Count.len r.second).congr
      intro v
      simp only [List.length_take]
      exact min_eq_left (Nat.le_of_lt_succ v.2.isLt)
    have read := (r.first.pair i).trans (Fast.pull h w)
    have test := read.inspect (fun o => o.getD false)
    apply (test.cons (r.first.pair (r.second.append read.tail))).congr
    intro v
    simp only [w,bitAt,List.head?_cons,Option.getD_some,List.tail_cons,tick,n,s,
      List.take_add_one]
  apply (Fast.iterate a b bound step).second.congr
  intro u
  simp only [List.take_of_length_le (Nat.le_succ _)]

variable {T : Task} (A : T.Approximation) (H : Hardware T)

def words (z : Factor × T.Input) : Tape := binary (Direction.target (H.family A z.1 z.2))

theorem word_bounds : Bounds Prod.fst (given T.enc) (fun z => (words A H z).length) := by
  intro r
  obtain ⟨P,h⟩ := H.lengths A r
  refine ⟨P,?_⟩
  rintro ⟨u,i⟩ e
  change u = r at e
  subst u
  have le : i.val.length ≤ (given T.enc (r,i)).length := by
    simp only [given,pairBits_length,Task.enc,binary_length]
    omega
  simp only [words,binary_length]
  exact (h i).1.trans (eval_mono_nat P le)

/-- Each indexed computation sees a unary index and returns a presence bit.
    This includes every index beyond the end and every candidate input. -/
structure Accessors : Prop where
  letter : BitsAt Prod.fst (given T.enc) (words A H)
  candidate : Indexed Prod.fst (given T.pair) (lists A H)

theorem of_accessors (h : ∀ (S : Task) (B : S.Approximation), ∃ D : Hardware S, Accessors B D) :
    APXHard := by
  apply of_indexed
  intro S B
  obtain ⟨D,g⟩ := h S B
  exact ⟨D,g.letter.gather (word_bounds B D),g.candidate⟩

end CubicHP.Machine.Stack
