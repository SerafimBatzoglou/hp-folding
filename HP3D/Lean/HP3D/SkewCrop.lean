module

public import HP3D.SkewInput

/-! Reserve eight complete slots at the far end of a physical half. The center of every remaining slot is still an actual subword in the required orientation. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
open Parse
variable {t : Sample} {n B M P W w s : ℕ} {p V δ : ℝ} {x y b : Gaps} {f : Bool}
  {F : Fin n → List Bool}

structure Crop (t : Sample) (n B : ℕ) (f : Bool) (x y : Gaps) : Prop where
  full : Sweep.Piece t f B (x++y)
  size : x.length+1=n*B
  extra : y.length=8*B

theorem Scale.crop (g : Scale t n B M P W w s V p δ) (h : Sweep.Piece t f B b) :
    ∃ x y, b=x++y ∧ Crop t n B f x y := by
  have e := h.length
  rw [g.spare,add_mul] at e
  have r := g.high
  have d := g.room.count
  have := Nat.le_mul_of_pos_right n (show 0<B by omega)
  refine ⟨b.take (n*B-1),b.drop (n*B-1),(List.take_append_drop ..).symm,
    by rwa [List.take_append_drop],?_,?_⟩
  · rw [List.length_take]; omega
  rw [List.length_drop]; omega

theorem Crop.extract (h : Crop t n B f x y) {u : ℕ} (d : u+M ≤ x.length) :
    ∃ a b : Gaps, ∃ k : ℕ, k+M ≤ t.len ∧ a.length=u ∧
      x=a++orient f (t.partWord k M)++b := by
  obtain ⟨a,b,k,e,l,q⟩ := h.full.extract (s:=u) (L:=M) (by rw [List.length_append]; omega)
  have b' := (Parse.oriented f (t.partWord k M)).2.2.trans (t.size_part e)
  have j := congrArg (List.take x.length) q
  rw [List.take_left,List.take_append,List.take_of_length_le (l:=a++orient f (t.partWord k M))
    (by rw [List.length_append]; omega)] at j
  exact ⟨a,_,_,e,l,j⟩

theorem Scale.slot (g : Scale t n B M P W w s V p δ) (h : Crop t n B f x y) (i : Fin n) :
    ∃ u l, Panel B M W w s V p δ (orient (Sweep.dir n f i) u) l ∧
      ∃ a b : Gaps, x=a++u++b ∧ i.val*B+P ≤ a.length ∧
        a.length+u.length+P ≤ (i.val+1)*B := by
  have := g.layout
  have := g.slack
  have := h.size
  have d := Nat.mul_le_mul_right B i.isLt
  rw [Nat.succ_mul] at d
  obtain ⟨a,b,k,e,z,r⟩ := h.extract (u:=i.val*B+P) (M:=M) (by omega)
  obtain ⟨l,q⟩ := g.panels _ e (f ^^ Sweep.dir n f i)
  have u := (Parse.oriented f (t.partWord k M)).2.2.trans (t.size_part e)
  refine ⟨_,l,?_,a,b,r,z.ge,by rw [Nat.succ_mul]; omega⟩
  rw [show orient (Sweep.dir n f i) (orient f (t.partWord k M)) =
    orient (f ^^ Sweep.dir n f i) (t.partWord k M) by
      cases f <;> cases Sweep.dir n _ i <;> simp [orient]]
  exact q

end

end HP3D.Profile.Runs.Skew
