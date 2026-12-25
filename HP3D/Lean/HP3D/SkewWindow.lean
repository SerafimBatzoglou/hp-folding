module

public import HP3D.SkewPrefix

/-! Compare an arbitrary interval in either column pattern with a genuine interval of input gaps, even if both ends fall in the same long run. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


structure First (a : Gaps) (x i : ℕ) : Prop where
  fits : i ≤ a.length
  lo : x ≤ cols (a.take i)
  hi : cols (a.take i) ≤ x+5
  least : ∀ r, x ≤ cols (a.take r) → i ≤ r

theorem first_cut (a : Gaps) {x : ℕ} (h : x ≤ cols a) :
    ∃ i, First a x i := by
  have e : ∃ i, x ≤ cols (a.take i) := ⟨a.length,by simpa⟩
  let i := Nat.find e
  have f : i ≤ a.length := Nat.find_min' e (by simpa)
  refine ⟨i,f,Nat.find_spec e,?_,fun _ g => Nat.find_min' e g⟩
  by_cases p : i=0
  · have := cols_le (a.take 0)
    rw [p]
    simp at this ⊢
    omega
  have u : ¬ x ≤ cols (a.take (i-1)) := Nat.find_min e (by change i-1 < i; omega)
  have g := (combine (a.take (i-1)) [a.get ⟨i-1,by omega⟩]).2.1
  have m := cols_le [a.get ⟨i-1,by omega⟩]
  rw [List.length_singleton,List.get_eq_getElem] at m
  rw [List.get_eq_getElem,← List.take_succ_eq_append_getElem (by omega : i-1 < a.length),
    Nat.sub_add_cancel (by omega : 1 ≤ i)] at g
  omega

theorem First.bound {x i : ℕ} {a : Gaps} (h : First a x i) (r : Bool) :
    gaps (a.take i) ≤ holes ((pattern r (sizes 1 a)).take x)+7 ∧
    holes ((pattern r (sizes 1 a)).take x) ≤ gaps (a.take i)+2 := by
  simpa only [List.take_append_drop] using before r (a.take i) (a.drop i) x h.lo h.hi

def countAt (l : List Bool) (x s : ℕ) := holes ((l.drop x).take s)

theorem window (a : Gaps) (r : Bool) {x s : ℕ} (h : x+s ≤ cols a) :
    ∃ i n, i+n ≤ a.length ∧ s ≤ n+9 ∧
      s ≤ cols (segment a i n)+8 ∧ cols (segment a i n) ≤ s+8 ∧
      gaps (segment a i n) ≤ countAt (pattern r (sizes 1 a)) x s + 13 := by
  obtain ⟨i,b⟩ := first_cut a (show x ≤ cols a by omega)
  obtain ⟨l,c⟩ := first_cut a h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (b.least l ((Nat.le_add_right x s).trans c.lo))
  have f : a.take i ++ segment a i n = a.take (i+n) := List.take_add.symm
  have u := combine (a.take i) (segment a i n)
  rw [f] at u
  have v := cols_le (segment a i n)
  rw [size c.fits] at v
  have := b.lo
  have := b.hi
  have := c.lo
  have := c.hi
  refine ⟨i,n,c.fits,by omega,by omega,by omega,?_⟩
  have := (b.bound r).2
  have d := (c.bound r).1
  rw [List.take_add (i:=x) (j:=s),holes_append] at d
  unfold countAt
  omega

end HP3D.Profile.Runs.Skew
