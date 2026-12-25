module

public import CubicHP.Feasible

/-! The actual contact score, including the backbone exclusion, and the
polynomial cost of each optimizer at any fixed run budget. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open Letter CubicHP.Machine.Stack

variable {U : Type} {x : U → Bits} {p : U → Path} {s : U → Word} {n : U → ℕ}

theorem Input.isH (a : Input x s) (i : Num x n) :
    Test x (fun u => (s u)[n u]? = some H) := by
  apply (Writes.bit a i true).iff
  intro u
  simp [letters]

theorem sumH (w : Word) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range w.length, if w[i]? = some H then f i else 0) =
      ∑ i ∈ hs w, f i.val := by
  rw [← Fin.sum_univ_eq_sum_range,hs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem Input.sumH (a : Input x s) {f : U → ℕ → ℕ}
    (compute : ∀ {V : Type} (g : V → U) {w : V → Bits} {j : V → ℕ},
      Writes w (fun v => x (g v)) → Num w j → Num w (fun v => f (g v) (j v))) :
    Num x (fun u => ∑ i ∈ hs (s u), f u i.val) := by
  have h := a.len.sum (f := fun u i => if (s u)[i]? = some H then f u i else 0)
    (fun {_} g {_ _} src j => ((a.via g src).isH j).cond (compute g src j) (Num.lit _ 0))
  exact h.congr fun _ => Cost.sumH _ _

theorem Input.hydro (a : Input x s) : Num x (fun u => (hs (s u)).card) := by
  apply (a.sumH (f := fun _ _ => 1) (fun {_} _ {_ _} _ _ => Num.lit _ 1)).congr
  intro u
  simp

theorem Motion.score (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (word : Input x s) : Num x (fun u => hits (s u) (p u)) := by
  let f := fun u i j => if i+1 < j ∧ Adj (CubicHP.Ratio.point (p u) i) (CubicHP.Ratio.point (p u) j) then 1 else 0
  have result : Num x (fun u => ∑ i ∈ hs (s u), ∑ j ∈ hs (s u), f u i.val j.val) := by
    apply word.sumH (f := fun u i => ∑ j ∈ hs (s u), f u i j.val)
    intro V g y i src ix
    have a := (h.via g src).point (fun v => ok (g v)) ix
    apply (word.via g src).sumH (f := fun v j => f (g v) (i v) j)
    intro W t z j sy jx
    have b := ((h.via g src).via t sy).point (fun v => ok (g (t v))) jx
    have test := (Num.lt (ix.via t sy).succ jx).and ((a.via t sy).adj b)
    exact test.cond (Num.lit _ 1) (Num.lit _ 0)
  apply result.congr
  intro u
  simp [f,hits]

theorem Motion.merit (h : Motion x p) (ok : ∀ u, ∀ d ∈ p u, d ∈ dirs)
    (word : Input x s) :
    Num x (fun u => Search.merit (s u) (p u)) :=
  (h.passes ok word).cond (h.score ok word).succ (Num.lit _ 0)

theorem Input.choose (word : Input x s) (b : ℕ) :
    Motion x (fun u => Search.choose b (s u)) := by
  let f := fun u => Search.merit (s u) ∘ Search.decode (s u).length b
  apply decoded word.len _ b
  apply (word.len.count b).winner (f := f)
  intro V g y j src ix
  have a := word.via g src
  exact (decoded a.len ix b).merit (fun _ => (Search.decoded ..).2) a

theorem optimizer (b : ℕ) :
    Nonempty (NPComplete.CookLevin.TM0ComputableInPolyTime letters id
      (fun s => (Search.choose b s).tail.flatMap encode)) := by
  have w : Input letters id := Writes.input letters
  exact Fast.poly () (b := id) (f := fun s => (Search.choose b s).tail.flatMap encode)
    (w.choose b).bits

end CubicHP.Ratio.Cost
