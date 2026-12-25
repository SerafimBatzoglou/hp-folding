module

public import SquareFold.ClosePrefix
public import SquareFold.ArcTerminal

/-! A wholly isolated row need not be trimmed. Keep every strictly
interior center in the other interval, paying at most one contact. -/
@[expose] public section
namespace SquareFold.Swing
open SquareHP Near
open Sites (Board)

structure CloseFirst (x y : ℕ → ℕ) (n t top : ℕ) : Prop extends CloseWindows x y n top where
  first : y 0 + t ≤ x 1
  right : x n + x 1 ≤ x (top+1) + x 0 + (top+1)
  mixed : ∀ l k, 1 ≤ l → l ≤ top → k = l ∨ k+l = top+1 →
    k ≤ t → x (l+(n-top)) + k ≤ y l + top

namespace Arcs
variable {w : Word} {b : Board w} {U V A : Finset ℤ}
  {u a : ℤ} {n : ℕ} {v : ℕ → ℤ}

namespace Indexed

theorem last_half {top : ℕ} (p : Indexed b U V u n v) (z : Low b top) (pos : 0 < top) (many : (top+1) < n) :
    loadAt U v n + loadAt U v 1 ≤ loadAt U v (top+1) + loadAt U v 0 + (top+1) := by
  let a := v (top+1)
  let c := v 1
  have ca : c < a := p.lt (by omega) (by omega)
  have lo : u ≤ c := p.lo (by omega)
  have hi : a < u+b.n := (p.tokens _ (p.mem _ many)).2
  let R := p.toFrame.rot (lo.trans ca.le) hi
  have m : (top+1) ≤ (outside (turn b V a) a (c+b.n)).card := by
    have sub : middle V c a ⊆ V := Finset.filter_subset _ _
    have ct := p.mid (i := 1) (by omega : 1 ≤ (top+1)) many
    have s : turn b (middle V c a) a ⊆ outside (turn b V a) a (c+b.n) := by
      intro y q
      obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp q
      obtain ⟨l,h,k⟩ := Finset.mem_filter.mp i
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ l,?_⟩
      unfold roll
      split <;> omega
    have e := Finset.card_le_card s
    unfold turn at e ⊢
    rw [p.right.roll_card b.pos sub] at e
    change 1+(middle V c a).card = (top+1)+1 at ct
    omega
  have bound := (R.half_open z le_rfl (by omega) m).1
  have d : Disjoint (front U c) (back U a) := by
    rw [Finset.disjoint_left]
    intro x i j
    have := (Finset.mem_filter.mp i).2
    have := (Finset.mem_filter.mp j).2
    omega
  have sub : front U c ∪ back U a ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have s : turn b (front U c ∪ back U a) a ⊆ span (turn b U a) a (c+b.n) := by
    intro y q
    obtain ⟨x,i,rfl⟩ := Finset.mem_image.mp q
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (sub i),?_⟩
    have := p.sites _ (sub i)
    simp only [front,back,Finset.mem_union,Finset.mem_filter] at i
    unfold roll
    split <;> omega
  have k := (Finset.card_le_card s).trans bound
  unfold turn at k
  rw [p.left.roll_card b.pos sub,Finset.card_union_of_disjoint d] at k
  have := split_card U a
  rw [p.total,p.zero]
  change U.card + (front U c).card ≤ (front U a).card + 0 + (top+1)
  omega

theorem close_first {top : ℕ} (p : Indexed b U V u n v) (z : Low b top)
    (pos : 0 < top) (many : top+1 < n) (sub : A ⊆ U)
    (first : ∀ x ∈ A, v 0 < x ∧ x < v 1) (clear : Clear b.n A V) :
    CloseFirst (loadAt U v) (afterAt U v) n A.card top := by
  have full : ∀ x ∈ A, v 0+4 ≤ x ∧ x+4 ≤ v 1 := by
    intro x m
    have := first _ m
    have := clear _ m _ (p.mem 0 (by omega))
    have := clear _ m _ (p.mem 1 (by omega))
    omega
  refine ⟨p.close_windows z (by omega),?_,p.last_half z pos many,?_⟩
  · have inside : A ⊆ span U (v 0+1) (v 1) :=
      fun _ m => Finset.mem_filter.mpr ⟨sub m,by have := first _ m; omega⟩
    have := Finset.card_le_card inside
    have := (p.inner_counts (i := 0) (j := 1) (by decide) (by omega)).2
    omega
  intro l k lo hi choice big
  let r := l+(n-top)
  have lr : l < r := by unfold r; omega
  have rn : r ≤ n := by unfold r; omega
  have q := p.out (i := 0) (j := r) (by omega) rn
  have m := p.mid lo (by omega)
  have := (p.inner_counts lr rn).2
  change loadAt U v r + k ≤ _
  by_contra! bad
  have outer : 0 < (outside V (v 0) (v r)).card := by unfold r at *; omega
  have bound := p.toFrame.close_pair z (p.hi rn) sub (d := v l) (C := span U (v l+1) (v r))
    (Finset.filter_subset _ _) (p.lo (by omega)) (s := 4) (t := 1)
    full (fun _ i => by have := (Finset.mem_filter.mp i).2; omega) (.inl ⟨rfl,rfl⟩)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp outer)
  unfold r at *
  omega

end Indexed

theorem Frame.close_slot {top : ℕ} (p : Frame b U V u) (z : Low b top) (pos : 0 < top)
    (sub : A ⊆ U) (after : Before V A) (clear : Clear b.n A V)
    (size : top+1 < V.card) :
    ∃ x y, CloseFirst x y V.card A.card top ∧ x 0 = 0 ∧ x V.card = U.card := by
  let a := V.max' (Finset.card_pos.mp (by omega))
  have m : a ∈ V := Finset.max'_mem _ _
  have e : a ∈ turn b V a := Finset.mem_image.mpr ⟨_,m,by simp [roll]⟩
  have aa := p.tokens a m
  have fr := p.rot aa.1 aa.2
  have count : (turn b V a).card = V.card := p.right.roll_card b.pos (Finset.Subset.refl _) a
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) a
  obtain ⟨v,g⟩ := fr.index e count
  have act : turn b A a = A := fixed b (a := a-1) (fun x i => by have := after a m x i; omega)
    |> fun j => by simpa only [turn,sub_add_cancel] using j
  have left : A ⊆ turn b U a := act ▸ (show turn b A a ⊆ turn b U a from Finset.image_mono _ sub)
  have order (x : ℤ) (i : x ∈ A) : v 0 < x ∧ x < v 1 := by
    rw [g.start]
    have high := g.lt (i := 0) (j := 1) (by decide) (by omega)
    rw [g.start] at high
    obtain ⟨y,j,r⟩ := Finset.mem_image.mp (g.mem 1 (by omega))
    have hy : y ≤ a := Finset.le_max' V y j
    have := p.tokens y j
    have := p.sites x (sub i)
    refine ⟨after a m x i,?_⟩
    unfold roll at r
    split at r <;> omega
  have clean := clear.roll_at (b := b) a
  rw [act] at clean
  exact ⟨_,_,g.close_first z pos size left order clean,g.zero,g.total.trans total⟩

end Arcs
end SquareFold.Swing
