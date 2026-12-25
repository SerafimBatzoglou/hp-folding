module

public import HP3D.ReturnCovalent

/-! A common interface for every return. Local volume includes all internal H-H chain edges and the extra guaranteed payment. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace LocalPath
open Grid Lower FccHP Face

def Delivery (w : Gaps) (s : Set Cell) (x y : Cell) (D : Finset Site) (k u : ℕ) :=
  ∃ (v : Track), Trace s x y (Lower.span w) v ∧ Simple v (Lower.span w) ∧
    Short k (steps v (Lower.span w)) ∧ ∃ B : Finset Site, Seen (Inside w) v B ∧
      2*(w.length - positives w + u) ≤ volume B + 2*links B D

variable {w : Gaps} {τ : ℕ → Prop} {s : Set Cell} {x y : Cell} {D : Finset Site}
  {k l u : ℕ} {p q : ℤ}

theorem paid (b : Buffered w) (a : Long.Prize τ D s x y (Lower.span w) k u)
    (h : ∀ i, τ i → Inside w i) (e : Sparse τ) (cost : k ≤ l) : Delivery w s x y D l u := by
  obtain ⟨B,v,t,j,g,r,l'⟩ := a
  have m : Seen τ v B := by
    intro z f
    obtain ⟨i,_,c,d⟩ := l' z f
    exact ⟨i,c,d⟩
  have := restore b t j m h e
  have := links_mono (m.sub h) (Finset.Subset.refl D)
  exact ⟨v,t,j,g.mono cost,_,mark_seen w v,by omega⟩

theorem external (b : Buffered w) (v : Track) (t : Trace s x y (Lower.span w) v)
    (j : Simple v (Lower.span w)) (g : Short k (steps v (Lower.span w)))
    {B : Finset Site} (m : Seen (Inside w) v B) (r : u ≤ links B D) (cost : k ≤ l) :
    Delivery w s x y D l u := by
  have z := slot_edges b t j
  have f := z.1.volume_le
  rw [z.2] at f
  have := links_mono (m.sub (w:=w) (fun _ => id)) (Finset.Subset.refl D)
  exact ⟨v,t,j,g.mono cost,_,mark_seen w v,by omega⟩

theorem short_path (b : Buffered w) {plus extra : Bool} (a : Earn w p q plus extra u)
    (k : ℕ) : Delivery w (corridor p q plus) (pt 0 p 0) (pt 1 q 0)
      (pool plus extra) (30+10*k) u := by
  obtain ⟨v,t,j,g,B,r,l⟩ := a
  exact external b v t j g l r (by omega)

theorem long_path (b : Buffered w) (a : 0 ≤ p ∧ p ≤ 2) (c : 0 ≤ q ∧ q ≤ 2)
    (e : k+1 ≤ positives w) (d : 7 ≤ k) (m : Long.Style) (extra : Bool) :
    Delivery w (m.rangeOf p q) (pt 0 p 0) (pt 1 q 0) (m.bank extra)
      (30+10*k) (Long.Style.award extra k m) := by
  obtain ⟨r,h,f⟩ := m.payment a c e d extra
  exact paid b f (fun _ v => v.inside h) (fun i l g => by
    have := Long.Mark.sparse h l g (Nat.lt_succ_self i); omega) le_rfl

theorem pair_path (b : Buffered w) (a : 0 ≤ p ∧ p ≤ 2) (c : 0 ≤ q ∧ q ≤ 2)
    (e : k+1 ≤ positives w) (d : 4 ≤ k) (f extra : Bool) :
    Delivery w (Face.reserved p q f) (pt 0 p 0) (pt 1 q 0) (donors f extra)
      (30+10*k) (4+2*f.toNat+extra.toNat) := by
  obtain ⟨i,j,l,m,o,h,g⟩ := choose_two w (by omega)
  have t : rise f ≤ 3 := by cases f <;> decide
  obtain ⟨v,r,s,u,y,z⟩ := visits a c f (Lower.span w) i j (by omega) (by omega) (by omega)
  apply paid (τ:=fun n => n=i ∨ n=j) (k:=23) b _ _ _ (by omega)
  · refine ⟨selectedSites f,v,r.mono (allowed p q f),s,u,?_,?_⟩
    · rw [Face.internal,donor_count]; omega
    intro w hw
    simp only [selectedSites,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨i,by omega,.inl rfl,congrArg site y⟩
    exact ⟨j,by omega,.inr rfl,congrArg site z⟩
  · rintro n (rfl|rfl)
    · exact ⟨by omega,by omega,h⟩
    exact ⟨by omega,by omega,g⟩
  unfold Sparse; intros; omega

end LocalPath

end HP3D.Profile.Runs.Returns
