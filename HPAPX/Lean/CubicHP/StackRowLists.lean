module

public import CubicHP.StackSliceBridge

/-! Construct, transform and read indexed rows of an arbitrary list. -/
@[expose] public section
namespace CubicHP.Machine.Stack

variable {U R : Type} {k : U → R} {x : U → Tape}

variable {l r : U → List Tape}

theorem Table.congr (h : Table k x l) (e : ∀ u, l u = r u) : Table k x r :=
  Fast.congr h fun u => congrArg tableBits (e u)

theorem Table.build (a : Count k x (fun u => (l u).length))
    (p : ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ w, Fin (l (f w)).length),
      Fast (fun w => k (f w)) z (fun w => x (f w)) →
      Count (fun w => k (f w)) z (fun w => (j w).val) →
      Fast (fun w => k (f w)) z (fun w => (l (f w))[(j w).val])) :
    Table k x l :=
  (Table.ofFn (y := fun u i => (l u)[i.val]) a p).congr fun _ => List.ofFn_getElem

variable {A : Type} {t : U → List A} {encode : A → Tape} {n : U → ℕ}

theorem Table.rows (h : Table k x (fun u => (t u).map encode)) :
    Count k x (fun u => (t u).length) :=
  h.len.congr fun _ => List.length_map _

theorem Table.row (h : Table k x (fun u => (t u).map encode)) (b : Count k x n)
    (lt : ∀ u, n u < (t u).length) : Fast k x (fun u => encode ((t u)[n u]'(lt u))) := by
  apply (h.read b).congr
  intro u
  simp only [List.getElem?_map,List.getElem?_eq_getElem (lt u),Option.map_some,Option.getD_some]

theorem Table.change (h : Table k x (fun u => (t u).map encode)) (out : A → Tape)
    (p : ∀ (W : Type) (f : W → U) (z : W → Tape) (a : W → A),
      Fast (fun w => k (f w)) z (fun w => encode (a w)) →
      Fast (fun w => k (f w)) z (fun w => out (a w))) :
    Table k x (fun u => (t u).map out) := by
  apply Table.build (h.rows.congr fun _ => (List.length_map _).symm)
  intro W f z j src idx
  have lt (w : W) : (j w).val < (t (f w)).length := by simpa using (j w).isLt
  apply (p W f z _ ((Table.trans src (h.pull f)).row idx lt)).congr
  intro w
  rw [List.getElem_map]

end CubicHP.Machine.Stack
