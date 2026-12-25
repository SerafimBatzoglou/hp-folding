module

public import CubicHP.WeaveScore

/-! Compile time-indexed positions to the prescribed bit encoding
and to a counter of actual contacts on the original word. -/
@[expose] public section
namespace CubicHP.Ratio.Cost
open CubicHP.Machine.Stack Weave

variable {U : Type} {x : U → Bits} {i : U → ℕ} {p : U → Prop}
    {y z : U → ℤ} {a b : U → Site}

theorem Num.signed (q : Num x i) : Signed x (fun u => (i u : ℤ)) :=
  ⟨_,_,q,Num.lit _ 0,fun _ => by simp⟩

theorem Signed.congr (h : Signed x y) (e : ∀ u, y u = z u) : Signed x z :=
  (funext e : y = z) ▸ h

theorem Signed.twice (h : Signed x y) : Signed x (fun u => 2*y u) :=
  (h.add h).congr (fun _ => (two_mul _).symm)

theorem Signed.neg (h : Signed x y) : Signed x (fun u => -y u) :=
  ((Signed.const _ 0).sub h).congr fun _ => zero_sub _

theorem Test.signed [∀ u, Decidable (p u)] (t : Test x p) (f : Signed x y) (g : Signed x z) :
    Signed x (fun u => if p u then y u else z u) := by
  obtain ⟨m,n,fm,fn,e⟩ := f
  obtain ⟨j,k,gj,gk,q⟩ := g
  refine ⟨_,_,t.cond fm gj,t.cond fn gk,fun u => ?_⟩
  dsimp only
  split
  · exact e _
  exact q _

theorem Test.loc [∀ u, Decidable (p u)] (t : Test x p) (f : Location x a) (g : Location x b) :
    Location x (fun u => if p u then a u else b u) := by
  refine ⟨(t.signed f.first g.first).congr ?_,(t.signed f.second g.second).congr ?_,
    (t.signed f.third g.third).congr ?_⟩
  all_goals intro u; split <;> rfl

theorem Location.congr (h : Location x a) (e : ∀ u, a u = b u) : Location x b :=
  (funext e : a = b) ▸ h

theorem Location.xyz {z' : U → ℤ} (f : Signed x y) (g : Signed x z) (h : Signed x z') :
    Location x (fun u => (y u,z u,z' u)) := ⟨f,g,h⟩

theorem Location.bits (h : Location x a) : Writes x (fun u => encode (a u)) := by
  have zero := Signed.const x 0
  have left := (h.first.eq zero).neg.dec
  have middle := (h.second.eq zero).neg.dec
  have right := (zero.le ((h.first.add h.second).add h.third)).neg.dec
  apply (left.append (middle.append right)).congr
  intro u
  simp [encode]

/-- Total evaluator. Its behavior beyond the final residue is unconstrained. -/
def Plots (f : Word → Line) : Prop :=
  ∀ {V : Type} {w : V → Bits} {s : V → Word} {j : V → ℕ},
    Input w s → Num w j → Location w (fun v => f (s v) (j v))

variable {f : Word → Line} {g : Solver}

theorem Plots.bits (cost : Plots f) (agree : ∀ w, ∀ i : Idx w, f w i.val = (g w).pos i) :
    Writes letters (fun w => output (g w)) := by
  have input : Input letters id := Writes.input _
  let step := fun w i => f w (i+1) - f w i
  apply (Num.collect (input.len.sub (Num.lit _ 1)) (f := fun w i => encode (step w i))
    (fun {_} s {_ _} src n =>
      ((cost (input.via s src) n.succ).sub (cost (input.via s src) n)).bits)).congr
  intro w
  have e : (List.range (w.length-1)).map (step w) = moves (g w) := by
    apply List.ext_getElem
    · simp [moves]
    intro i hi _
    simp at hi
    simp only [List.getElem_map,List.getElem_range,step,moves,List.getElem_ofFn]
    rw [agree w ⟨i+1,by omega⟩,agree w ⟨i,by omega⟩]
  rw [output,← e,List.flatMap_map]
  rfl

theorem Plots.value (cost : Plots f) (agree : ∀ w, ∀ i : Idx w, f w i.val = (g w).pos i) :
    Num letters (fun w => (g w).score) := by
  have input : Input letters id := Writes.input _
  let hit := fun w i j => if i+1 < j ∧ Adj (f w i) (f w j) then 1 else (0 : ℕ)
  have q : Num letters (fun w => ∑ i ∈ hs w, ∑ j ∈ hs w, hit w i.val j.val) := by
    apply input.sumH (f := fun w i => ∑ j ∈ hs w, hit w i j.val)
    intro V s y i src ix
    have a := input.via s src
    have left := cost a ix
    apply a.sumH (f := fun v j => hit (s v) (i v) j)
    intro W t z j sy jx
    have right := cost (a.via t sy) jx
    have test := (Num.lt (ix.via t sy).succ jx).and ((left.via t sy).adj right)
    exact test.cond (Num.lit _ 1) (Num.lit _ 0)
  apply q.congr
  intro w
  simp [hit,agree,Fold.score]

theorem Plots.program (cost : Plots f) (agree : ∀ w, ∀ i : Idx w, f w i.val = (g w).pos i) :
    Program g := ⟨cost.bits agree,cost.value agree⟩

/-- Use the straight walk for short inputs. The eventual portfolio
compares the geometric candidates only on the large branch. -/
theorem Plots.large (cost : Plots f)
    (valid : ∀ w, cutoff ≤ minority w → ∃ g : Fold w, ∀ i : Idx w, f w i.val = g.pos i) :
    ∃ m : Solver, Program m ∧
      ∀ w, cutoff ≤ minority w → ∀ i : Idx w, f w i.val = (m w).pos i := by
  let m : Solver := fun w => if h : cutoff ≤ minority w then (valid w h).choose else line w
  let q : Word → Line := fun w i => if cutoff ≤ minority w then f w i else (i,0,0)
  have a : Plots q := by
    intro V y s j u k
    exact ((Num.lit _ cutoff).cmp u.minorityCount).loc (cost u k)
      (.xyz k.signed (.const _ 0) (.const _ 0))
  have b (w : Word) (h : cutoff ≤ minority w) (i : Idx w) : f w i.val = (m w).pos i := by
    rw [show m w = (valid w h).choose by simp [m,h]]
    exact (valid w h).choose_spec i
  refine ⟨m,a.program ?_,b⟩
  intro w i
  by_cases h : cutoff ≤ minority w
  · simpa only [q,ite_eq_left h] using b w h i
  simp [q,h,m,line]

end CubicHP.Ratio.Cost
