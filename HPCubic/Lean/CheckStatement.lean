import CubicHP

/-! Unpack the result using ordinary integer distance, a set of index
pairs, explicit step bits and a single polynomial in word length. -/
open CubicHP NPComplete.CookLevin
namespace CheckStatement

abbrev Point := ℤ × ℤ × ℤ
abbrev Placement (w : List Letter) := Fin w.length → Point

def dist (a b : Point) : ℕ :=
  (b.1 - a.1).natAbs + (b.2.1 - a.2.1).natAbs + (b.2.2 - a.2.2).natAbs

theorem neighbors (a b : Point) : dist a b = 1 ↔ Adj a b := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨r,s,t⟩ := b
  simp only [dist,Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.mk_sub_mk,Prod.mk.injEq]
  omega

def legal (w : List Letter) (p : Placement w) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin w.length, i.val+1 = j.val → dist (p i) (p j) = 1

def contacts (w : List Letter) (p : Placement w) : ℕ :=
  ((Finset.univ : Finset (Fin w.length)).sigma fun _ => (Finset.univ : Finset (Fin w.length)))
    |>.filter (fun e => w.get e.1 = .H ∧ w.get e.2 = .H ∧ e.1.val+1 < e.2.val ∧
      dist (p e.1) (p e.2) = 1) |>.card

theorem count (w : List Letter) (f : Fold w) : contacts w f.pos = f.score := by
  unfold contacts Fold.score
  rw [← Finset.card_sigma]
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter,Finset.mem_sigma,Finset.mem_univ,mem_hs,neighbors]
  tauto

def stepBits (w : List Letter) (p : Placement w) : List Bool :=
  (List.ofFn fun i : Fin (w.length-1) =>
    p ⟨i.val+1,by omega⟩ - p ⟨i.val,by omega⟩).flatMap fun v =>
      [decide (v.1 ≠ 0),decide (v.2.1 ≠ 0),decide (v.1 + v.2.1 + v.2.2 < 0)]

theorem all_words :
    ∃ (machine : TM0ComputableAux Bool) (time : Polynomial ℕ),
      ∀ w : List Letter, ∃ p : Placement w, legal w p ∧
        MachineOutputsInTime machine.M
          (tapeSymbols (w.map fun c => decide (c = .H)))
          (tapeSymbols (stepBits w p)) (time.eval w.length) ∧
        ∀ q : Placement w, legal w q → 199 * contacts w q ≤ 500 * contacts w p := by
  obtain ⟨solve,⟨machine⟩,bound⟩ := Ratio.cubic_199_500
  refine ⟨machine.toTM0ComputableAux,machine.time,?_⟩
  intro w
  refine ⟨(solve w).pos,⟨(solve w).unique,fun i j e =>
    (neighbors _ _).mpr ((solve w).step i j e)⟩,?_,?_⟩
  · have m := machine.outputsFun w
    rw [Ratio.letters_length] at m
    exact m
  rintro q ⟨a,b⟩
  let other : Fold w := ⟨q,a,fun i j e => (neighbors _ _).mp (b i j e)⟩
  rw [count,show contacts w q = other.score from count w other]
  exact bound w other

#print axioms all_words
end CheckStatement
