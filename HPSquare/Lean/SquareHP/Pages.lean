module

public import SquareHP.Change

/-! Long enough tails force a common left-right page assignment with no
    alternating contacts on a page. No shape constraints on the fold. -/
@[expose] public section
namespace SquareHP
open Flux
variable {w : Word}

def Tailed (w : Word) : Prop :=
  ∀ i ∈ hs w, ∀ j ∈ hs w, i.val < j.val →
    (j.val+1-i.val)^2 < i.val ∧ (j.val+1-i.val)^2 < w.length-1-j.val

namespace Fold
variable (f : Fold w) {i j k l : Idx w}

theorem ends (tail : Tailed w) (hi : i ∈ hs w) (m : j ∈ f.mates i)
    (ord : i.val < j.val) :
    f.lhs (f.winding i j) 0 = 0 ∧ f.mark i j = f.mark j i := by
  have s := f.supported m ord
  have v := f.vanish i j
  have hj := (f.mem_mates.mp m).1
  obtain ⟨u,r⟩ := tail i hi j hj ord
  have h := Nat.pow_le_pow_left (f.rim_size i j) 2
  have start := f.escape v s (a := 0) i.isLt (by omega)
  have stop := f.escape v s (a := j.val) (b := w.length-1) (by omega) (h.trans_lt r)
  obtain ⟨a,_,la,ea⟩ := start
  obtain ⟨b,lb,ub,eb⟩ := stop
  rw [f.propagate m ord (by omega) (by omega : a+1 < w.length),
      ite_eq_right (not_le.mpr la),ite_eq_right (not_le.mpr (la.trans ord))] at ea
  rw [f.propagate m ord (by omega) (by omega : b+1 < w.length),
      ite_eq_left (ord.le.trans lb),ite_eq_left lb] at eb
  omega

theorem left_iff (i j : Idx w) : f.mark i j = 1 ↔ f.onLeft i j := by
  simp [mark]

theorem page_symm (tail : Tailed w) (hi : i ∈ hs w) (m : j ∈ f.mates i) :
    f.onLeft i j ↔ f.onLeft j i := by
  have ord : i.val ≠ j.val := fun e => f.mate_ne m (congrArg f.pos (Fin.ext e))
  rw [← f.left_iff, ← f.left_iff]
  rcases lt_or_gt_of_ne ord with a|a
  · rw [(f.ends tail hi m a).2]
  · rw [(f.ends tail (f.mem_mates.mp m).1 (f.mate_symm hi m) a).2]

theorem values (tail : Tailed w) (hi : i ∈ hs w) (m : j ∈ f.mates i)
    (ord : i.val < j.val) (hk : Internal k) :
    let inside := i.val ≤ k.val ∧ k.val < j.val
    let F := f.winding i j
    f.lhs F k.val = (if inside then f.mark i j else 0) ∧
    f.rhs F k.val = (if inside then f.mark i j - 1 else 0) := by
  obtain ⟨ini,eq⟩ := f.ends tail hi m ord
  have first := (tail i hi j (f.mem_mates.mp m).1 ord).1
  have a := f.propagate m ord (by omega) hk.2
  let u : Idx w := ⟨k.val+1,hk.2⟩
  have b := f.winding_forward m ord (show k.val+1 = u.val from rfl)
  rw [← f.at_index k, ← f.at_index u] at b
  change f.lhs (f.winding i j) k.val - f.rhs (f.winding i j) k.val = _ at b
  dsimp only
  split_ifs at * <;> omega

theorem two_pages (cap : Capped w) (tail : Tailed w)
    (hi : i ∈ hs w) (hk : k ∈ hs w)
    (a : j ∈ f.mates i) (b : l ∈ f.mates k)
    (ik : i.val < k.val) (kj : k.val < j.val) (jl : j.val < l.val) :
    f.onLeft i j ↔ ¬ f.onLeft k l := by
  have hl := (f.mem_mates.mp b).1
  have ck : Internal k := cap k hk
  have cl : Internal l := cap l hl
  have ord := ik.trans kj
  have inside := f.values tail hi a ord ck
  have outside := f.values tail hi a ord cl
  dsimp only at inside outside
  rw [ite_eq_left (And.intro ik.le kj), ite_eq_left (And.intro ik.le kj)] at inside
  have miss : ¬ (i.val ≤ l.val ∧ l.val < j.val) := by omega
  rw [ite_eq_right miss,ite_eq_right miss] at outside
  have qk := f.other_quiet a (show k ≠ i from ne_of_gt ik) (show k ≠ j from ne_of_lt kj)
  have ql := f.other_quiet a (show l ≠ i from ne_of_gt (ord.trans jl)) (show l ≠ j from ne_of_gt jl)
  have same := sub_eq_zero.mp (qk _ (f.mem_mates.mp b).2.2 (f.mate_free b))
  have rev := f.mate_symm hk b
  have zero : f.winding i j (left (f.pos l) (f.pos k)) = 0 := by
    by_cases u : f.onLeft l k
    · exact (f.left_transfer cl ql u).symm.trans outside.1
    · exact (f.right_transfer cl ql rev u).symm.trans outside.2
  have e := same.trans zero
  by_cases u : f.onLeft k l
  · have t := (f.left_transfer ck qk u).trans e
    rw [inside.1] at t
    rw [← f.left_iff i j]
    simp [u,t]
  · have t := (f.right_transfer ck qk b u).trans e
    rw [inside.2] at t
    rw [← f.left_iff i j]
    simp [u,sub_eq_zero.mp t]

end Fold
end SquareHP
