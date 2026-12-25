module

public import SquareFold.CloseOrigin
public import SquareFold.Nested15A27
public import SquareFold.Nested14A28
public import SquareFold.Nested14A29

/-! Numerical exclusions apply also to larger sets. Keep the indicated
centers in the designated group when thinning the two rows. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP Near SquareFold.Units
open Sites (Board)
variable {w : Word} {b : Board w} {U V A S T : Finset ℤ} {u : ℤ}
    {n a t top : ℕ}

theorem Frame.thin (p : Frame b U V u) (l : S ⊆ U) (r : T ⊆ V) :
    Frame b S T u where
  left x h y k := p.left x (l h) y (l k)
  right x h y k := p.right x (r h) y (r k)
  center := ⟨Finset.Subset.rfl,fun x h => p.center.2 x (l h)⟩
  partner := ⟨Finset.Subset.rfl,fun x h => p.partner.2 x (r h)⟩
  parity x h y k := p.parity x (l h) y (r k)
  sites x h := p.sites x (l h)
  tokens y h := p.tokens y (r h)

def Exclusion (n a top t : ℕ) : Prop :=
  ∀ {X Y : ℕ → ℕ}, Wheel X Y n a top → NoRoutes X Y (gain n 0 t) n top →
    Y 0 + t ≤ X 1 → False

theorem Bunch.small (group : Bunch b U V A u) (p : Frame b U V u) (z : Low b top)
    (ban : Exclusion n a top t) (size : n ≤ V.card) (num : a ≤ U.card)
    (pos : 0 < top) (many : top+1 < n) (fit : t ≤ a) : A.card < t := by
  by_contra! bad
  obtain ⟨C,c,nc⟩ := Finset.exists_subset_card_eq bad
  obtain ⟨S,cs,s,ns⟩ := Finset.exists_subsuperset_card_eq (c.trans group.sub) (nc.le.trans fit) num
  obtain ⟨T,r,nt⟩ := Finset.exists_subset_card_eq size
  obtain ⟨e,lo,hi,cut⟩ := group.cut
  have g : Bunch b S T C u :=
    ⟨cs,fun x i y j => group.clear x (c i) y (r j),e,lo,hi,
      fun x i y j => cut x (c i) y (r j)⟩
  obtain ⟨D,_,_,_,R,m,f,card,_,placed,_⟩ := g.origin (p.thin s r) nt (by omega)
  have eq : D.card = a := m.trans ns
  have count : (R C).card = t := (card C cs).trans nc
  have wheel := f.wheel z pos many
  have routes := f.marked_routes z placed (by omega) count.ge
  have peak := (f.peak z pos many (by omega) placed.sub placed.clear placed.slot).first
  rw [count] at peak
  rw [eq] at wheel routes peak
  exact ban wheel routes peak

variable {L M D : Finset (Idx w)} {rev : Bool} {h : ℤ}

theorem nested_bin (s : Alignment.Sides L M) (d : Disjoint L M) (l : L ⊆ D) (r : M ⊆ D)
    (z : Low (Sites.board rev D) 11) (i : h ∈ armB rev M)
    (size : n ≤ (mids rev M).card) (num : a ≤ units L)
    (test : (n = 15 ∧ a = 27 ∧ t = 6) ∨ (n = 14 ∧ a = 28 ∧ t = 6) ∨
      (n = 14 ∧ a = 29 ∧ t = 5)) :
    (outX rev L M h : ℤ) ≤ t + lost L M := by
  have e : (X rev (centers L)).card = units L := by rw [X_card,center_card]
  have group := one_bunch (D := D) s d i
  have f := physical s d l r rev
  have ban : Exclusion n a 11 (t+1) := by
    rcases test with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact fun p => p.noPeak15_27_7
    · exact fun p => p.noPeak14_28_7
    exact fun p => p.noPeak14_29_6
  have := group.small f z ban size (by omega) (by decide) (by omega) (by omega)
  have := bin_loss rev L M h
  omega

end SquareFold.Swing.Arcs
