module

public import CubicHP.StackListSize

/-! Discover the exact end of an indexed candidate list without a supplied count algorithm. -/
@[expose] public section
namespace CubicHP.Machine.Stack

open NPComplete.CookLevin Polynomial BinarySource Ratios

def entry (xs : List Candidate) (i : ℕ) :=
  decide (i < xs.length) :: binary (xs[i]?.getD [])

variable {U R : Type} {k : U → R} {x : U → Tape} {xs : U → List Candidate}

def Indexed (k : U → R) (x : U → Tape) (xs : U → List Candidate) :=
  Fast (fun z : U × ℕ => k z.1) (fun z => pairBits (x z.1) (unary z.2))
    (fun z => entry (xs z.1) z.2)

theorem Indexed.count (h : Indexed k x xs) (b : Bounds k x (fun u => (xs u).length)) :
    Count k x (fun u => (xs u).length) := by
  let n := fun u => (xs u).length
  let s := fun u i => pairBits (x u) (unary i)
  have a : Fast k x (fun u => s u 0) := (Fast.refl k x).pair (Fast.const k x [])
  have bound : RangeBound k x n s := by
    intro r
    obtain ⟨P,e⟩ := b r
    refine ⟨C 2 * X + C 1 + P, fun u key j hj => ?_⟩
    simp only [s,pairBits_length,unary_length,eval_add,eval_mul,eval_X,eval_C]
    exact Nat.add_le_add_left (hj.trans (e _ key)) _
  have step : Fast (tag k n) (fun v => s v.1 v.2.val)
      (fun v => tick (s v.1) (n v.1) v.2.val) := by
    let w := fun v : Visit n => (v.1,v.2.val)
    have r := Fast.refl (tag k n) (fun v => s v.1 v.2.val)
    have i : Count _ _ (fun v : Visit n => v.2.val) := r.second
    have next := r.first.pair i.succ
    have test := (Fast.pull h w).inspect (fun o => o.getD false)
    exact test.cons next
  have c : Count k x (fun u => n u + 1) := (Fast.iterate a b bound step).second
  exact c.pred

theorem Indexed.candidates (h : Indexed k x xs) (b : Bounds k x (fun u => (xs u).length)) :
    Candidates k x xs where
  count := h.count b
  fetch := by
    intro V g z j a c
    exact ((a.pair c).trans (Fast.pull h (fun v : V => (g v,j v)))).tail

structure WordAndEntry {T : Task} (A : T.Approximation) (H : Hardware T) : Prop where
  word : Fast Prod.fst (given T.enc)
    (fun z => binary (Direction.target (H.family A z.1 z.2)))
  entry : Indexed Prod.fst (given T.pair) (lists A H)

theorem of_indexed (h : ∀ (S : Task) (B : S.Approximation), ∃ D : Hardware S, WordAndEntry B D) :
    APXHard := by
  apply of_generators
  intro S B
  obtain ⟨D,g⟩ := h S B
  exact ⟨D,g.word,g.entry.candidates (list_bounds B D)⟩

end CubicHP.Machine.Stack
