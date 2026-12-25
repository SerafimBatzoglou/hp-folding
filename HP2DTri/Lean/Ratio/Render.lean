module
public import Ratio.Emit

/-! Translate a list of moves to a sequence of blocks of offsets.
Concatenation retains the edge across every block boundary. -/
@[expose] public section
namespace Ratio

def middle (ms : List Move) (ns : List ℕ) := (List.zipWith Move.steps ms ns).flatten

theorem delta_extend (d p : Site) (ms : List Move) (ns : List ℕ) (r : ℕ) :
    delta (p :: extendSites d p ms ns r) = middle ms ns ++ List.replicate r d := by
  induction ms generalizing p ns with
  | nil => exact delta_tail _ _ _
  | cons m ms ih =>
    cases ns with
    | nil => exact delta_tail _ _ _
    | cons n ns =>
      rw [extendSites,← List.cons_append]
      have h : (p :: m.render p n).getLast? = some (p+m.q) := by
        rw [List.getLast?_cons]
        simp [Move.render,Move.sites]
      rw [delta_append h,ih,delta_render]
      simp [middle,List.zipWith,Move.steps]

theorem delta_plan (b : Plan) (l : ℕ) (ns : List ℕ) (r : ℕ) :
    delta (b.render l ns r) = List.replicate l (-b.first) ++
      (middle b.moves ns ++ List.replicate r b.last) := by
  have h : (initial b.first l).getLast? = some 0 := by rw [initial,List.getLast?_reverse]; rfl
  rw [Plan.render,delta_append h,delta_initial,delta_extend]

theorem on_range {A : Type} {xs : List A} {f : ℕ → A}
    (h : ∀ i (hi : i < xs.length), f i = xs[i]) :
    (List.range xs.length).map f = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa using h i hi

theorem middle_index (f : ℕ → Move) (ns : List ℕ) :
    middle ((List.range ns.length).map f) ns =
      (List.range ns.length).flatMap (fun i => (f i).steps (Cost.request ns i)) := by
  unfold middle
  rw [List.flatMap_def]
  congr 1
  symm
  have e : (List.zipWith Move.steps ((List.range ns.length).map f) ns).length =
      ns.length := by simp
  conv => lhs; arg 2; arg 1; rw [← e]
  apply on_range
  intro i hi
  have h := e ▸ hi
  simp [List.getElem_zipWith, Cost.request, show i < ns.length by omega]

namespace Cost
open Machine.Stack

variable {U V : Type} {x y : U → Bits} {s : U → List ℕ} {l r : U → ℕ}

theorem Writes.reverse (a : Writes x y) : Writes x (fun u => (y u).reverse) := by
  let f := fun u i => decide ((y u)[(y u).length-(i+1)]? = some true)
  have out : Writes x (fun u => collect (fun i => [f u i]) (y u).length) := by
    apply Num.collect a.len (f := fun u i => [f u i])
    intro V g z j src ix
    exact ((a.via g src).bit ((a.len.via g src).sub ix.succ) true).dec
  apply out.congr
  intro u
  have h : (List.range (y u).length).map (f u) = (y u).reverse := by
    rw [← List.length_reverse (as := y u)]
    apply on_range
    intro i hi
    have k : i + ((y u).length - (i+1)) + 1 = (y u).length := by
      rw [List.length_reverse] at hi
      omega
    unfold f
    rw [← List.getElem?_reverse' k,List.getElem?_eq_getElem hi]
    simp
  rw [← h,collect,← List.flatMap_map (f u) (fun b => [b]),List.flatMap_singleton']

theorem Emit.backward {xs : U → List Site} (h : Emit x (fun u => delta (xs u))) :
    Emit x (fun u => delta (xs u).reverse) := by
  intro e
  apply (Writes.reverse (h (fun d => (e (-d)).reverse))).congr
  intro u
  dsimp only
  rw [delta_reverse,List.flatMap_map,List.reverse_flatMap]
  simp [Function.comp_def]

end Cost
end Ratio
