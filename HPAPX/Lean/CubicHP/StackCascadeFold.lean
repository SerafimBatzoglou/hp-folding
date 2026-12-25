module

public import CubicHP.StackCodeDigit

/-! Iterate the symbol program on the actual ancestor path, with only one symbol in the fold state. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Coding

open NPComplete.CookLevin CubicHP.Code Ratios
variable {U : Type} {k : U → Factor} {x : U → Tape} {g i j : U → ℕ} {B : ℕ}

theorem expand (h : SymbolProgram B)
    (t : Fast k x (fun u => request (k u))) (a : Count k x g) (b : Count k x j)
    (v : ∀ u, Alphabet (radius B (k u)) (height (radius B (k u)) (g u)))
    (z : Fast k x (fun u => List.ofFn (v u))) :
    Fast k x (fun u => List.ofFn (leaf (Coded.labels B (k u)) (j u) _ (v u))) := by
  let r := fun u => radius B (k u)
  let n := fun u => height (r u) (g u)
  let path := fun u i => atLevel (Coded.labels B (k u)) (j u) (v u) i
  let s := fun u i => List.ofFn (path u i)
  have rad := parameter B t
  have depth : Count k x n := heightCount rad a
  have init : Fast k x (fun u => s u (n u)) :=
    z.congr fun u => congrArg List.ofFn (atRoot (Coded.labels B (k u)) (j u) (v u)).symm
  have space : RangeBound k x n s := by
    intro f
    obtain ⟨P,e⟩ := (upper rad a).bound f
    refine ⟨P,fun u key i hi => ?_⟩
    dsimp only [s,path]
    rw [List.length_ofFn]
    exact (Nat.pow_le_pow_left (scales (r u) hi) 4).trans ((root_width (r u) (g u)).trans (e u key))
  have step : Retreat k x n s := by
    let input := fun w : Earlier n =>
      pairBits (x w.1) (pairBits (unary w.2.val) (s w.1 (w.2.val+1)))
    let key := fun w : Earlier n => k w.1
    have p := Fast.refl key input
    have src := p.first
    have req := src.trans (t.pull Sigma.fst)
    have count : Count key input (fun w => g w.1) := src.trans (a.pull Sigma.fst)
    have pkt : Count key input (fun w => j w.1) := src.trans (b.pull Sigma.fst)
    have idx : Count key input (fun w => w.2.val) := p.second.first
    have sz := scaleAt (parameter B req) count idx (fun w => w.2.isLt.le)
    have port := digitFast (B := B) req count idx pkt (fun w => w.2.isLt)
    apply (h _ key input _ (fun w => path w.1 (w.2.val+1))
      (fun w => digit (r w.1) w.2.val (j w.1)) req idx sz port p.second.second).congr
    intro w
    exact congrArg List.ofFn
      (lower (Coded.labels B (k w.1)) (j w.1) (v w.1) w.2.val w.2.isLt).symm
  apply (Fast.reverseFold (s := s) depth init space step).congr
  intro u
  exact congrArg List.ofFn (atZero _ _ _)

end CubicHP.Machine.Stack.Coding
