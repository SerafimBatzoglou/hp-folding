module

public import HP3D.SixProxy

/-! Bracket an emitted window with HP cuts strictly inside its right endpoint. Transfer any estimate uniform on sample segments through either orientation. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

theorem frame (a : Gaps) {x s : ℕ} (p : 1 ≤ s) (h : x+s ≤ Columns.span a) :
    ∃ b c d, a=b++c++d ∧ x ≤ Columns.span b ∧ Columns.span (b++c) ≤ x+s ∧
      s ≤ Columns.span c+4 ∧ Columns.span c ≤ s+4 := by
  obtain ⟨i,b⟩ := near a (show x ≤ Columns.span a by omega)
  obtain ⟨j,c⟩ := near a (show x+s-1 ≤ Columns.span a by omega)
  have l := b.first j ((show x ≤ x+s-1 by omega).trans c.le)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have e : a.take i ++ segment a i n = a.take (i+n) := List.take_add.symm
  have u := glue (a.take i) (segment a i n) 2
  rw [e] at u
  have := b.le
  have := b.hi
  have := c.le
  have := c.hi
  refine ⟨a.take i,segment a i n,a.drop (i+n),by rw [e,List.take_append_drop],b.le,?_,
    by omega,by omega⟩
  rw [e]
  omega

def report (f : Bool) (a : Gaps) := Runs.total (sizes 1 a) (proxy f)

theorem report_rev (f : Bool) (a : Gaps) : report f a.reverse = report f a := by
  simp [report,Parse.reverse,Runs.total,List.map_reverse]

theorem report_le (f : Bool) (a : Gaps) : report f a ≤ Columns.span a := by
  simp only [report,Columns.span,Runs.total,emitted]
  induction sizes 1 a with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (charge_limit f m).2 ih

theorem subword {t : Sample} {rev : Bool} {i n : ℕ} {a b c : Gaps}
    (u : i+n ≤ t.len) (e : orient rev (t.partWord i n) = a++b++c) :
    ∃ j, j+b.length ≤ t.len ∧ b=orient rev (t.partWord j b.length) := by
  have aux (x y z : Gaps) (h : t.partWord i n = x++y++z) :
      i+x.length+y.length ≤ t.len ∧ y=t.partWord (i+x.length) y.length := by
    have d := t.size_part u
    rw [h,List.length_append,List.length_append] at d
    refine ⟨by omega,?_⟩
    rw [← segment_part (l:=n) t (by omega),h]
    simp [segment]
  cases rev
  · exact ⟨_,aux _ _ _ e⟩
  have p : t.partWord i n = c.reverse++b.reverse++a.reverse := by
    simpa [orient] using congrArg List.reverse e
  obtain ⟨x,y⟩ := aux _ _ _ p
  simp only [List.length_reverse] at x y
  exact ⟨_,x,by simpa [orient] using congrArg List.reverse y⟩

def estimate (f : Bool) (ρ δ : ℝ) (b : Gaps) :=
  report f b ≤ (ρ+δ)*Columns.span b ∧
    ρ*Columns.span b ≤ max 0 (report f b) + δ*Columns.span b

def Smooth (t : Sample) (f : Bool) (ρ δ : ℝ) :=
  ∀ i n, i+n ≤ t.len → t.span ≤ n → estimate f ρ δ (t.partWord i n)

theorem Smooth.apply {t : Sample} {f : Bool} {ρ δ : ℝ} (g : Smooth t f ρ δ)
    {rev : Bool} {i n : ℕ} {a b c : Gaps} (u : i+n ≤ t.len)
    (e : orient rev (t.partWord i n) = a++b++c) (d : t.span ≤ Columns.span b) :
    estimate f ρ δ b := by
  obtain ⟨j,p,h⟩ := subword u e
  have w := g j _ p (d.trans (ceiling b))
  rw [h,estimate,span_orient]
  unfold estimate at w
  cases rev <;> simpa [orient,report_rev] using w

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
