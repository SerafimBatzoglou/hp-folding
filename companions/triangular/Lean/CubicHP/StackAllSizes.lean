module

public import CubicHP.StackNormalSize

/-! Compute both dimensions after all amplification rounds without assuming one-round effectiveness. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Rounds

open NPComplete.CookLevin Amplify

def shape (p : Problem) := pairBits (unary p.rows) (unary p.vars)

def BySize {L C : ℕ} (A : Amplifier L C) :=
  ∀ {V : Type} {v : V → Tape} {q : V → Problem},
    Fast (fun _ => ()) v (fun i => shape (q i)) →
    Fast (fun _ => ()) v (fun i => shape (A.step (q i)).out)

variable {L C : ℕ} {A : Amplifier L C}

theorem shape_machine (h : BySize A) :
    Poly shape shape (fun p => (A.amplify p).out) := by
  let k := fun _ : Problem => ()
  let n := Amplifier.rounds
  let a := fun p i => shape (A.run p i).out
  have start := Fast.refl k shape
  have r : Count k shape Problem.rows := start.first
  have v : Count k shape Problem.vars := start.second
  have b : Count k shape (cap C) :=
    v.add ((((Count.const k shape 2).mul r).pow C).mul r)
  have space : RangeBound k shape n a := by
    intro u
    obtain ⟨P,e⟩ := (((b.add b).add b).succ.bound u)
    refine ⟨P,fun p key i hi => ?_⟩
    apply le_trans _ (e p key)
    obtain ⟨vars,rows⟩ := sizes A p hi
    simp only [a,shape,pairBits_length,unary_length]
    omega
  apply Fast.poly ()
  apply Fast.fold (a := a) (n := n) r.clog start space
  exact h (q := fun z : Visit n => (A.run z.1 z.2.val).out) (Advance.state k shape n a)

theorem concrete : BySize Normalize.amplifier := by
  intro V v q r
  obtain ⟨x,y⟩ := fixed_dimensions (p := q) (k := fun _ => ()) (x := v) r.first
  exact Fast.pair x y

theorem full_shape : Poly shape shape (fun p => (Normalize.amplifier.amplify p).out) :=
  shape_machine concrete

theorem shape_from {U R : Type} {k : U → R} {x : U → Tape} {p : U → Problem}
    (d : BySize A) (h : Supplies k x p) :
    Fast k x (fun u => shape (A.amplify (p u)).out) :=
  Fast.call (v := p) (a := shape) (Fast.pair h.rows h.vars) (shape_machine d)

theorem source_shape {T : Task} (B : T.Approximation) (H : Hardware T) :
    Fast Pins.Input.ratio (Pins.payload B)
      (fun z => shape (Normalize.amplifier.amplify (Pins.problem B H z)).out) :=
  shape_from (p := Pins.problem B H) concrete (Pins.supply B H)

end CubicHP.Machine.Stack.Rounds
