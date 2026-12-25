module

public import HP3D.DepthPrefix

/-! Bracket any window in the column sequence by a genuine contiguous input interval. One pair of cuts works at all heights. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

open Posts

structure First (j : ℕ) (a : Gaps) (x i : ℕ) : Prop where
  fits : i ≤ a.length
  lo : x ≤ (stream j (a.take i)).length
  hi : (stream j (a.take i)).length ≤ x+3074
  least : ∀ r, x ≤ (stream j (a.take r)).length → i ≤ r

theorem first_cut (j : ℕ) (a : Gaps) {x : ℕ} (h : x ≤ (stream j a).length) :
    ∃ i, First j a x i := by
  have e : ∃ i, x ≤ (stream j (a.take i)).length := ⟨a.length,by simpa⟩
  let i := Nat.find e
  have f : i ≤ a.length := Nat.find_min' e (by simpa)
  refine ⟨i,f,Nat.find_spec e,?_,fun _ g => Nat.find_min' e g⟩
  by_cases p : i=0
  · have := stream_size j (a.take 0)
    rw [p]
    simp at this ⊢
    omega
  have u : ¬ x ≤ (stream j (a.take (i-1))).length := Nat.find_min e (by change i-1 < i; omega)
  have g := extend j (a.take (i-1)) (a.get ⟨i-1,by omega⟩)
  rw [List.get_eq_getElem,← List.take_succ_eq_append_getElem (by omega : i-1 < a.length),
    Nat.sub_add_cancel (by omega : 1 ≤ i)] at g
  omega

theorem First.bound {j x i : ℕ} {a : Gaps} (h : First j a x i) (r : ℕ) :
    layer (stream j (a.take i)) r ≤ layer ((stream j a).take x) r + 5162 ∧
    layer ((stream j a).take x) r ≤ layer (stream j (a.take i)) r + 2089 := by
  simpa only [List.take_append_drop] using
    prefix_bound j r (a.take i) (a.drop i) x h.lo h.hi

def countAt (l : List Post) (x s r : ℕ) := layer ((l.drop x).take s) r

theorem window (j : ℕ) (a : Gaps) {x s : ℕ} (h : x+s ≤ (stream j a).length) :
    ∃ i n, i+n ≤ a.length ∧ s ≤ n+6147 ∧
      s ≤ (stream j (segment a i n)).length+6146 ∧
      (stream j (segment a i n)).length ≤ s+6147 ∧
      ∀ r, layer (stream j (segment a i n)) r ≤ countAt (stream j a) x s r + 10364 := by
  obtain ⟨i,b⟩ := first_cut j a (show x ≤ (stream j a).length by omega)
  obtain ⟨l,c⟩ := first_cut j a h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (b.least l ((Nat.le_add_right x s).trans c.lo))
  have f : a.take i ++ segment a i n = a.take (i+n) := List.take_add.symm
  have u (r : ℕ) := combine j r (a.take i) (segment a i n)
  simp only [f] at u
  have := u 0
  have v := stream_size j (segment a i n)
  rw [size c.fits] at v
  have := b.lo
  have := b.hi
  have := c.lo
  have := c.hi
  refine ⟨i,n,c.fits,by omega,by omega,by omega,?_⟩
  intro r
  have := (u r).2.2
  have := (b.bound r).2
  have d := (c.bound r).1
  rw [List.take_add (i:=x) (j:=s),layer,layer,List.countP_append] at d
  unfold countAt
  unfold layer at *
  omega

end

end HP3D.Profile.Runs.Depth
