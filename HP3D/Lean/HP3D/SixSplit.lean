module

public import HP3D.SixOrder

/-! Split before a real H, reserving the final outgoing gap of the entire sample. Each half is oriented from the split outward. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

structure Piece (t : Sample) (f : Bool) (B : ℕ) (b : Gaps) : Prop where
  length : b.length+1=t.n*B
  factor : ∃ p q, t.block=p++orient f b++q

theorem pieces {t : Sample} {B : ℕ} (e : t.len=2*(t.n*B)) :
    ∃ a b : Gaps, ∃ m r : ℕ, t.block = a.reverse++[m]++b++[r] ∧
      Piece t true B a ∧ Piece t false B b := by
  let L := t.n*B
  have d : t.block.length=2*L := t.length.trans e
  have g : 0 < L := by have := t.positive; rw [e] at this; unfold L; omega
  have split (u : Gaps) (l : u.length=L) :
      ∃ x m, u=x++[m] ∧ x.length+1=L := by
    rcases List.eq_nil_or_concat u with rfl|⟨x,m,rfl⟩
    · simp at l; omega
    exact ⟨_,_,List.concat_eq_append,by simpa using l⟩
  obtain ⟨x,m,i,p⟩ := split (t.block.take L) (by rw [List.length_take,d]; omega)
  obtain ⟨y,r,j,q⟩ := split (t.block.drop L) (by rw [List.length_drop,d]; omega)
  have s := List.take_append_drop L t.block
  rw [i,j] at s
  refine ⟨x.reverse,y,m,r,by simp; simpa using s.symm,⟨by rwa [List.length_reverse],?_⟩,q,?_⟩
  · exact ⟨[],m::(y++[r]),by simpa [orient] using s.symm⟩
  exact ⟨x++[m],[r],by simpa [orient] using s.symm⟩

variable {t : Sample} {B P L : ℕ} {f : Bool} {b : Gaps}

theorem Piece.extract (p : Piece t f B b) {s : ℕ} (e : s+L ≤ b.length) :
    ∃ x y : Gaps, ∃ k : ℕ, k+L ≤ t.len ∧ x.length=s ∧
      b=x++orient f (t.partWord k L)++y := by
  let a := segment b s L
  have g : a.length=L := Profile.size e
  have m : b=b.take s++a++b.drop (s+L) := by
    rw [show b.take s++a=b.take (s+L) from List.take_add.symm,List.take_append_drop]
  obtain ⟨u,v,h⟩ := p.factor
  have d : ∃ l r, t.block=l++orient f a++r := by
    rw [h,m]
    cases f
    · exact ⟨u++b.take s,b.drop (s+L)++v,by simp [orient]⟩
    exact ⟨u++(b.drop (s+L)).reverse,(b.take s).reverse++v,by simp [orient]⟩
  obtain ⟨l,r,z⟩ := d
  have c := t.length
  rw [z,List.length_append,List.length_append,(Parse.oriented ..).2.2,g] at c
  have k : l.length+L ≤ t.len := by omega
  have j : t.partWord l.length L=orient f a := by
    rw [← t.cut k,z]
    have y : (orient f a).length=L := (Parse.oriented ..).2.2.trans g
    simp [segment,← y]
  refine ⟨b.take s,b.drop (s+L),_,k,by rw [List.length_take]; omega,?_⟩
  rw [j,show orient f (orient f a)=a by cases f <;> simp [orient]]
  exact m

end Sweep
end

end Tiles

end HP3D.Profile.Runs
