module

public import SquareFold.ArcTransfer

/-! Rotate a terminal group of isolated centers to slot zero.
The untrimmed group is already clear of both adjacent midpoints. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V A : Finset ℤ} {u a : ℤ}

theorem Clear.roll_at (h : Clear b.n A V) (a : ℤ) :
    Clear b.n (turn b A a) (turn b V a) := by
  intro x i y j
  obtain ⟨s,l,rfl⟩ := Finset.mem_image.mp i
  obtain ⟨t,r,rfl⟩ := Finset.mem_image.mp j
  have := h _ l _ r
  have := b.even
  have := b.pos
  unfold roll
  split_ifs <;> exact ⟨by omega,by omega,by omega,by omega⟩

theorem Frame.slot_window {top : ℕ} (p : Frame b U V u) (z : Limited b top) (pos : 0 < top)
    (sub : A ⊆ U) (after : Before V A) (clear : Clear b.n A V)
    (size : top+1 < V.card) :
    ∃ x, FirstSlot x V.card A.card top ∧ x 0 = 0 ∧ x V.card = U.card := by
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
  exact ⟨_,g.first_slot z pos size left order clean,g.zero,g.total.trans total⟩

theorem Frame.terminal (p : Frame b U V u) (z : Short b)
    (sub : A ⊆ U) (after : Before V A) (clear : Clear b.n A V)
    (size : 14 < V.card) :
    (V.card = 17 → 34 ≤ U.card → A.card ≤ 11) ∧
    (V.card = 18 → 33 ≤ U.card → A.card ≤ 9) := by
  obtain ⟨x,k,zero,last⟩ := p.slot_window z (by decide) sub after clear size
  constructor
  · intro eq big
    rw [eq] at k last
    exact k.seventeen (by omega)
  intro eq big
  rw [eq] at k last
  exact k.eighteen (by omega)

end SquareFold.Swing.Arcs
