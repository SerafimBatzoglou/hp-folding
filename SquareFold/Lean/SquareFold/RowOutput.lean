module

public import SquareFold.RowPoint

/-! Produce exactly the binary direction triples of the public
decoder, using the verified single-tape compiler. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}
  {w : U → Word} {i j : ∀ u, Idx (w u)}

theorem branch {p : U → Prop} [DecidablePred p] {a b : U → Tape}
    (d : Check k x p) (l : Fast k x a) (r : Fast k x b) :
    Fast k x (fun u => if p u then a u else b u) :=
  (d.out.guard l r).congr fun _ => by simp

def code (a b : ℕ × ℕ) : Tape :=
  if b.1 ≠ a.1 then
    if b.1 = a.1+1 then binary [0,0,0] else binary [0,0,1]
  else if b.2 ≠ a.2 then
    if b.2 = a.2+1 then binary [0,1,0] else binary [0,1,1]
  else binary [1,0,1]

theorem code_eq (a b : ℕ × ℕ) :
    code a b = binary (CubicHP.Direction.triple
      (((b.1:ℤ)-a.1),((b.2:ℤ)-a.2),0)) := by
  simp only [code,CubicHP.Direction.triple]
  split_ifs <;> first | rfl | omega

theorem triple (bits : Fast k x (fun u => input (w u))) (K : ℕ)
    (l : Count k x (fun u => (i u).val)) (r : Count k x (fun u => (j u).val)) :
    Fast k x (fun u => code (point (w u) K (i u)) (point (w u) K (j u))) := by
  have a := abscissa (i := i) bits K l
  have b := abscissa (i := j) bits K r
  have c := ordinate (i := i) bits K l
  have d := ordinate (i := j) bits K r
  exact branch (Check.eq b a).neg
    (branch (Check.eq b a.succ) (Fast.const _ _ _) (Fast.const _ _ _))
    (branch (Check.eq d c).neg
      (branch (Check.eq d c.succ) (Fast.const _ _ _) (Fast.const _ _ _)) (Fast.const _ _ _))

abbrev Slot (w : Word) := Fin ((Binary.liftWord w).length-1)

def before (w : Word) (s : Slot w) : Idx w :=
  (Binary.ix w).symm ⟨s.val,by omega⟩

def after (w : Word) (s : Slot w) : Idx w :=
  (Binary.ix w).symm ⟨s.val+1,by omega⟩

def piece (w : Word) (K : ℕ) (s : Slot w) :=
  code (point w K (before w s)) (point w K (after w s))

theorem pieces (w : Word) (K : ℕ) :
    (List.ofFn (piece w K)).flatten = binary (Code.answer K w) := by
  rw [Code.answer,Binary.encode,CubicHP.Direction.encode,CubicHP.Direction.pack,
    CubicHP.Direction.moves,binary,List.map_flatMap,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext s
  rw [piece,code_eq]
  rfl

theorem output (bits : Fast k x (fun u => input (w u))) (K : ℕ) :
    Fast k x (fun u => binary (Code.answer K (w u))) := by
  have n : Count k x (fun u => (Binary.liftWord (w u)).length-1) :=
    (inputSize bits).pred.congr fun _ => by simp
  have tab : Table k x (fun u => List.ofFn (piece (w u) K)) := by
    apply Table.ofFn n
    intro V g y s src idx
    exact triple (w := w ∘ g) (i := fun v => before (w (g v)) (s v))
      (j := fun v => after (w (g v)) (s v)) (src.trans (bits.pull g)) K idx idx.succ
  exact tab.joined.congr fun u => pieces (w u) K

theorem poly (K : ℕ) : Poly input binary (Code.answer K) :=
  Fast.poly () (output (w := id) (Fast.refl _ input) K)

/-- A single machine for all inputs at the chosen crossing bound. -/
theorem thin_optimizer (K : ℕ) :
    ∃ algorithm : Word → CubicHP.BinarySource.Candidate,
      Nonempty (NPComplete.CookLevin.TM0ComputableInPolyTime input binary algorithm) ∧
      ∀ w, ∃ f : Fold w, Binary.decode w (algorithm w) = some f ∧ legal w f.pos ∧
        ∀ q, legal w q → Thin q K → contacts w q ≤ contacts w f.pos := by
  refine ⟨Code.answer K,poly K,fun w => ⟨Binary.normalized (Code.draw w K),
    Binary.roundtrip _,walk_ok _,?_⟩⟩
  intro q h t
  rw [contacts_score,Binary.preserves,← contacts_score]
  exact Code.dominates w K q h t

theorem of_thin {K : ℕ} (h : Code.Enough K) : Certified :=
  Code.certified h (poly K)

end SquareFold.Sweep.Time
