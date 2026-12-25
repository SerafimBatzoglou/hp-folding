module

public import CubicHP.StackGameBack

/-! Binary input format for arbitrary indexed two-query games with a fixed numbered alphabet. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Games

open NPComplete.CookLevin Amplify LongCode
variable {U R B : Type} {k : U → R} {x : U → Tape}
  {V I : U → Type} (v : ∀ u, Numbering (V u)) (i : ∀ u, Numbering (I u))
  (b : Numbering B) (G : ∀ u, Game (V u) (I u) B)

def record (u : U) (e : I u) :=
  pairBits (unary ((v u).idx ((G u).src e)).val)
    (pairBits (unary ((v u).idx ((G u).dst e)).val)
      (unary ((b.pair b).words.idx ((G u).rel e)).val))

def encoded (u : U) :=
  pairBits (unary (v u).n) (tableBits
    (List.ofFn (fun j => record v b G u ((i u).idx.symm j))))

theorem read (t : Fast k x (encoded v i b G)) : Available k x v i G := by
  have tab : Table k x (fun u => List.ofFn
      (fun j => record v b G u ((i u).idx.symm j))) := t.second
  refine ⟨t.first,tab.ofFn_len,?_⟩
  intro W f z e src num
  have records := Table.trans src (tab.pull f)
  have found : Fast (fun w => k (f w)) z (fun w => record v b G (f w) (e w)) := by
    apply (records.get (fun w => (i (f w)).idx (e w)) num).congr
    intro w
    rw [Equiv.symm_apply_apply]
  exact ⟨found.first,found.second.first,Selects.of_count (b.pair b).words found.second.second⟩

variable [∀ u, Nonempty (I u)]

theorem compile_machine :
    Poly (encoded v i b G) problemBits (fun u => (G u).compile (v u) (i u) b) :=
  Fast.poly () ((read v i b G (Fast.refl (fun _ => ()) _)).compile b)

end CubicHP.Machine.Stack.Games
