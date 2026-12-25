module

public import SquareFold.PublicWalk

/-! A formulation with just Boolean strings, integer coordinates,
the output code and a deterministic machine with a polynomial clock. -/
@[expose] public section
namespace SquareFold.Public
open SquareHP CubicHP.Machine NPComplete.CookLevin
variable {n : ℕ}

def adjacent (p q : ℤ × ℤ) : Prop :=
  (p.1-q.1).natAbs+(p.2-q.2).natAbs = 1

instance (p q : ℤ × ℤ) : Decidable (adjacent p q) := by unfold adjacent; infer_instance

def walk (p : Fin n → ℤ × ℤ) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin n, i.val+1 = j.val → adjacent (p i) (p j)

def score (hydrophobic : Fin n → Bool) (p : Fin n → ℤ × ℤ) : ℕ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n =>
    (hydrophobic ij.1 = true ∧ hydrophobic ij.2 = true) ∧
    ij.1.val+1 < ij.2.val ∧ adjacent (p ij.1) (p ij.2))).card

/-- Both ends are free. The competitor may start anywhere. -/
def result (hydrophobic : Fin n → Bool) (output : List Bool) : Prop :=
  ∃ p : Fin n → ℤ × ℤ,
    walk p ∧ (∀ i, i.val = 0 → p i = (0,0)) ∧
    output = instructions p ∧ output.length = 3*(n-1) ∧
    ∃ best : Fin n → ℤ × ℤ, walk best ∧
      (∀ q, walk q → score hydrophobic q ≤ score hydrophobic best) ∧
      (69*score hydrophobic best + 199)/200 ≤ score hydrophobic p

def Theorem : Prop :=
  ∃ algorithm : List Bool → List Bool,
    Nonempty (TM0ComputableInPolyTime id id algorithm) ∧
    ∀ s, result s.get (algorithm s)

def labels (w : Word) (i : Fin w.length) : Bool := decide (w.get i = .H)

theorem count (w : Word) (p : Fin w.length → ℤ × ℤ) :
    score (labels w) p = contacts w p := by
  unfold score contacts
  simp only [labels,decide_eq_true_eq,← Finset.filter_product,Finset.filter_filter,
    Finset.univ_product_univ,adjacent,unit]

theorem names (w : Word) (out : List Bool) :
    result (input w).get out ↔ result (labels w) out := by
  have aux {k : ℕ} {f : Fin k → Bool} (h : List.ofFn f = input w) :
      result (input w).get out ↔ result f out := by
    rw [← h]
    have e : (List.ofFn f).length = k := List.length_ofFn
    have cast (a b : ℕ) (eq : a = b) (p : Fin a → Bool) (q : Fin b → Bool)
        (same : ∀ i, p i = q (i.cast eq)) : result p out ↔ result q out := by
      subst b
      have : p = q := funext same
      rw [this]
    apply cast _ _ e
    intro i
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  apply aux
  unfold labels input
  rw [← List.ofFn_get w,List.map_ofFn]
  simp [Function.comp_def]

theorem statement (proof : Certified) : Theorem := by
  obtain ⟨algorithm,⟨tm⟩,good⟩ := proof
  refine ⟨fun s => binary (algorithm (Bits.word s)),⟨⟨tm.toTM0ComputableAux,tm.time,?_⟩⟩,?_⟩
  · intro s
    have h := tm.outputsFun (Bits.word s)
    rw [Bits.back] at h
    exact h
  intro s
  suffices ∀ w, result (input w).get (binary (algorithm w)) by
    exact (congrArg (fun v : List Bool => result v.get (binary (algorithm (Bits.word s))))
      (Bits.back s)).mp (this (Bits.word s))
  intro w
  apply (names w _).mpr
  obtain ⟨p,ok,l,all⟩ := good w
  obtain ⟨ins,zero⟩ := read_walk ok
  obtain ⟨q,g,h⟩ := (Bits.greatest w).1
  refine ⟨p.pos,l,zero,ins,?_,q,g,?_,?_⟩
  · simp only [binary,List.length_map,Binary.size ok]
  · intro r legalR
    rw [count,count,h]
    exact (Bits.greatest w).2 _ ⟨r,legalR,rfl⟩
  rw [count,count]
  exact (target_iff _ _).mpr (all q g)

end SquareFold.Public
