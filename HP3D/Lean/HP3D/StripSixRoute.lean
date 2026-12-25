module

public import HP3D.StripSixBook

/-! Turn a single checked path on a padded prefix into a transfer from one actual class to another. The last zero, one or two positions before the next frontier need no special cases. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

def pad (v : Flags) : Flags := [true,true,true] ++ v
def path (A N : ℕ) (v : Flags) (a b : Class) (l : List ℕ) :=
  route A N (inlet (phase b)) (3-offset b)
    (inlet (phase a)) ((pad v).drop (offset a)) l

theorem pad_ok {c : Flags} (e : c.length=3) (v : Flags) : below (c++v) (pad v) := by
  apply below_app
  match c with
  | [x,y,z] => simp [below]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e

theorem transfer {A N : ℕ} (g : checked A N) {c v : Flags} (e : c.length=3)
    {a b : Class} {l : List ℕ} (h : path A N v a b l) {t : Flags} {z : ℤ}
    (q : Account b ((c++v).drop v.length ++ t) z) :
    Account a (c++v++t) (wage A l+z) := by
  have i : offset a ≤ 2 := by unfold offset; omega
  have j : offset b ≤ 2 := by unfold offset; omega
  have k := route_size h
  rw [List.length_drop,pad,List.length_append] at k
  change 3-offset b ≤ 3+v.length-offset a at k
  have y := (below_parts (pad_ok e v) (offset a)).2
  have a0 : offset a ≤ (c++v).length := by simp; omega
  have b0 : offset b ≤ ((c++v).drop v.length).length := by simp; omega
  unfold Account at q ⊢
  rw [List.drop_append_of_le_length a0,← at_inlet]
  apply run g h y
  rw [List.drop_append_of_le_length b0,List.drop_drop] at q
  rw [List.drop_drop,List.length_drop,List.length_append,e,
    show offset a+(3+v.length-offset a-(3-offset b))=v.length+offset b by omega,at_inlet]
  exact q

abbrev Paths := List (Class × List ℕ)

def slot (x : Paths) (i : Class) := x[i.val]?.getD (0,[])
def perm (x : Paths) (i : Class) := (slot x i).1
def trace (x : Paths) (i : Class) := (slot x i).2

def test (A N : ℕ) (v : Flags) (x : Paths) : Bool :=
  decide ((∀ i j : Class, perm x i = perm x j → i=j) ∧
    (∀ i : Class, path A N v i (perm x i) (trace x i) = true) ∧
    6*(due v:ℤ) ≤ wage A (trace x 0)+wage A (trace x 1)+wage A (trace x 2)+
      wage A (trace x 3)+wage A (trace x 4)+wage A (trace x 5))

theorem test_ok {A N : ℕ} (g : checked A N) {v : Flags} {x : Paths}
    (h : test A N v x) : Stop v := by
  rw [test,decide_eq_true_eq] at h
  have m : Function.Injective (perm x) := fun {i j} e => h.1 i j e
  let σ := Equiv.ofBijective (perm x) ⟨m,_root_.Finite.surjective_of_injective m⟩
  intro c e
  refine ⟨σ,fun i => wage A (trace x i),?_,fun i _ _ => transfer g e (h.2.1 i)⟩
  rw [show (∑ i, wage A (trace x i)) =
      wage A (trace x 0)+wage A (trace x 1)+wage A (trace x 2)+
        wage A (trace x 3)+wage A (trace x 4)+wage A (trace x 5) by
    simp [Class,Fin.sum_univ_succ,add_assoc]]
  exact h.2.2

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
