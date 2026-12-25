module

public import HP3D.RefinedCost
public import HP3D.StripSixTree

/-! Check a permutation of six paths on a common input. Exactly three positions are unknown at the frontier, including those before the chosen starting offset. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Refined
open Six

def pad (v : Flags) : Flags := [false,false,false] ++ v
def path (A N : ℕ) (v : Flags) (a b : Class) (l : List ℕ) :=
  route A N (inlet (Six.phase b)) (3-Six.offset b)
    (inlet (Six.phase a)) (3-Six.offset a) ((pad v).drop (Six.offset a)) l

theorem pad_ok {c : Flags} (e : c.length=3) (v : Flags) : Agree 3 (c++v) (pad v) := by
  have h : (c++v).drop 3=v := by
    rw [← e,List.drop_append_length]
  exact ⟨by simp [pad,e]; omega,h.trans (by rfl)⟩

theorem transfer {A N : ℕ} (g : Valid A 0 N) {c v : Flags} (e : c.length=3)
    {a b : Class} {l : List ℕ} (h : path A N v a b l) {t : Flags} {z : ℤ}
    (q : Account b ((c++v).drop v.length ++ t) z) :
    Account a (c++v++t) (wage A l+z) := by
  have i : Six.offset a ≤ 2 := by unfold Six.offset; omega
  have j : Six.offset b ≤ 2 := by unfold Six.offset; omega
  have k := route_size h
  rw [List.length_drop,pad,List.length_append] at k
  change 3-Six.offset b ≤ 3+v.length-Six.offset a at k
  have y := (pad_ok e v).drop (Six.offset a)
  have a0 : Six.offset a ≤ (c++v).length := by simp; omega
  have b0 : Six.offset b ≤ ((c++v).drop v.length).length := by simp; omega
  unfold Account at q ⊢
  rw [List.drop_append_of_le_length a0,← at_inlet]
  apply run g h y
  rw [List.drop_append_of_le_length b0,List.drop_drop] at q
  rw [List.drop_drop,List.length_drop,List.length_append,e,
    show Six.offset a+(3+v.length-Six.offset a-(3-Six.offset b))=v.length+Six.offset b by omega,at_inlet]
  exact q

def test (A N : ℕ) (v : Flags) (x : Paths) : Bool :=
  decide ((∀ i j : Class, perm x i = perm x j → i=j) ∧
    (∀ i : Class, path A N v i (perm x i) (Six.trace x i) = true) ∧
    6*fee v ≤ wage A (Six.trace x 0)+wage A (Six.trace x 1)+wage A (Six.trace x 2)+
      wage A (Six.trace x 3)+wage A (Six.trace x 4)+wage A (Six.trace x 5))

theorem test_ok {A N : ℕ} (g : Valid A 0 N) {v : Flags} {x : Paths}
    (h : test A N v x) : Stop v := by
  rw [test,decide_eq_true_eq] at h
  have m : Function.Injective (perm x) := fun {i j} e => h.1 i j e
  let σ := Equiv.ofBijective (perm x) ⟨m,_root_.Finite.surjective_of_injective m⟩
  intro c e
  refine ⟨σ,fun i => wage A (Six.trace x i),?_,fun i _ _ => transfer g e (h.2.1 i)⟩
  rw [show (∑ i, wage A (Six.trace x i)) =
      wage A (Six.trace x 0)+wage A (Six.trace x 1)+wage A (Six.trace x 2)+
        wage A (Six.trace x 3)+wage A (Six.trace x 4)+wage A (Six.trace x 5) by
    simp [Class,Fin.sum_univ_succ,add_assoc]]
  exact h.2.2

end Detour.Library.Refined

end HP3D.Profile.Runs.Strip
