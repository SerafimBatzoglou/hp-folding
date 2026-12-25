module

public import FccHP.Regular

/-! Count actual endpoints in a short group of rows. A selected
interior height supplies two H endpoints per axial position. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {L U : ℤ} {S : Finset (ℤ × ℤ)}

def MiddleRow (l u : ℤ → ℤ) (r : ℤ × ℤ) := l r.1 < r.2 ∧ r.2 < u r.1

namespace Slab
variable (a : f.Slab x d v p q N l u)

def Start (a : f.Slab x d v p q N l u) (L U : ℤ) (k : ℕ) (i : Idx w) :=
  a.top.Starts L U k (f.pos i) ∨ a.bottom.Starts L U k (f.pos i)

theorem h_rows (good : f.RegularBox x N k) (wide : 21*k < N)
    (room : -(N : ℤ) < L ∧ U < N)
    (rows : ∀ r ∈ S, L < r.1 ∧ r.1 < U ∧ MiddleRow l u r) :
    ∃ H : Finset (Idx w), H.card = S.card * (20*k) * 2 ∧
      ∀ i ∈ H, i ∈ hs w ∧ LongTip k i ∧ a.Start L U k i := by
  let B := S ×ˢ Finset.range (20*k)
  let g (t : (ℤ × ℤ) × ℕ) := grid x d v p t.1.1 t.2 t.1.2
  have inj : Set.InjOn g B := by
    rintro ⟨⟨r,i⟩,j⟩ _ ⟨⟨s,b⟩,h⟩ _ eq
    change grid x d v p r j i = grid x d v p s h b at eq
    obtain ⟨l1,l2,l3⟩ := a.frame.grid_eq eq
    exact Prod.ext (Prod.ext l1 l3) (by dsimp; omega)
  have loc (t : (ℤ × ℤ) × ℕ) (h : t ∈ B) :
      f.Interior (g t) ∧ g t ∈ box (3*N+4) x := by
    obtain ⟨r,j⟩ := Finset.mem_product.mp h
    obtain ⟨m,n,lo,hi⟩ := rows _ r
    have lj := Finset.mem_range.mp j
    have sz : Small N t.1.1 := by unfold Small; omega
    have sj : Small N (t.2 : ℤ) := by unfold Small; omega
    have low := a.low.control (by have := a.low0; unfold Small; omega) sz
    have high := a.high.control (by rw [a.high0]; unfold Small; decide) sz
    have si : Small (N+2) t.1.2 := by unfold Small at *; omega
    exact ⟨(a.columns _ _ sz sj).inner _ lo hi,box_mono (a.frame.grid_box x sz sj si) (by omega)⟩
  obtain ⟨I,card,hits⟩ := f.index_set B g inj (by
    intro t h
    obtain ⟨i,_,m⟩ := Finset.mem_image.mp (loc t h).1.1
    exact ⟨i,m⟩)
  have centers (i : Idx w) (m : i ∈ I) : Center i ∧ Regular k i := by
    obtain ⟨t,h,e⟩ := hits i m
    have r := loc t h
    rw [← e] at r
    exact ⟨r.1.center,good _ r.2⟩
  refine ⟨I.biUnion bonded,?_,?_⟩
  · rw [arms_count I centers,card]
    simp only [B,Finset.card_product,Finset.card_range]
  intro i m
  obtain ⟨t,h,b⟩ := Finset.mem_biUnion.mp m
  obtain ⟨c,r⟩ := centers t h
  have u' := (r.arms c).2 i b
  obtain ⟨bi,e⟩ := Finset.mem_filter.mp b
  refine ⟨bi,u',?_⟩
  obtain ⟨v',m',eq⟩ := hits t h
  obtain ⟨row,col⟩ := Finset.mem_product.mp m'
  obtain ⟨ll,rr,lo,hi⟩ := rows _ row
  have j := Finset.mem_range.mp col
  have edge := f.adj_of_along e
  rw [eq] at edge
  obtain ⟨s,mt⟩ := Finset.card_pos.mp (show 0 < (alt i).card by
    rw [show (alt i).card = 1 from u'.one]; decide)
  obtain ⟨z,j',l1,l2,m1,m2,which⟩ := a.neighbor (z := v'.1.1) (j := v'.2)
    (by omega) (by omega) lo hi edge ⟨_,f.alt_opp mt⟩
  rcases which with high|low
  · exact .inl ⟨z,j',by omega,by omega,by omega,by omega,.inl high⟩
  · exact .inr ⟨z,j',by omega,by omega,by omega,by omega,.inl low⟩

theorem peak_row (good : f.RegularBox x N k) (wide : 21*k < N)
    (room : -(N : ℤ) < L ∧ U < N) {z : ℤ} (range : L ≤ z ∧ z ≤ U) (pk : a.top.Peak z) :
    ∃ P : Finset (Idx w), P.card = 20*k ∧
      ∀ i ∈ P, i ∉ hs w ∧ LongTip k i ∧ a.Start L U k i := by
  let J := Finset.range (20*k)
  let g (j : ℕ) := a.top.outer z j
  have inj : Set.InjOn g J := by
    intro i _ j _ eq
    have b := (a.top.unique (z := z) (j := i) (z' := z) (j' := j)
      (.inr rfl) (.inr eq)).2
    omega
  have mark (j : ℕ) (h : j ∈ J) : f.marks (g j) = {a.top.base z j} := by
    have m := Finset.mem_range.mp h
    exact a.top.peak_mark (by omega) (by omega) pk
  obtain ⟨P,card,hits⟩ := f.index_set J g inj (by
    intro j h
    obtain ⟨i,e,_⟩ := single_tip (mark j h)
    exact ⟨i,e⟩)
  refine ⟨P,card.trans (Finset.card_range _),?_⟩
  intro i hi
  obtain ⟨j,h,e⟩ := hits i hi
  have m := Finset.mem_range.mp h
  have sz : Small N z := by unfold Small; omega
  have sj : Small N (j : ℤ) := by unfold Small; omega
  have white : g j ∉ f.black := (a.top.colors sz sj).2
  have tip : Tip i := by
    rw [Tip,← f.marks_card i,e,mark j h,Finset.card_singleton]
  have near : f.pos i ∈ box (3*N+4) x := by
    rw [e]
    have n := a.frame.grid_box x sz sj
      (a.high.control (by rw [a.high0]; unfold Small; decide) sz)
    exact box_mono (box_add n (adj_box (adj_add a.frame.normal _))) (by omega)
  refine ⟨fun b => white (e ▸ (f.black_pos.mpr b)),(good i near).length tip,?_⟩
  exact .inl ⟨z,j,range.1,range.2,by omega,by omega,.inr e⟩

end Slab
end FccHP.Fold
