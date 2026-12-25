module

public import HP3D.SixRates

/-! Uniform marginal probability for a site after shifting a row. The same rate bounds the row's signed price from above up to the tolerance. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace MaskRows

def sight (s : ℕ) (f : Bool) (l : List Chunk) (x : ℤ) (b : Fin s) : ℝ :=
  if x ∈ mask f b.val l then 1 else 0

theorem count_sight (s : ℕ) (f : Bool) (l : List Chunk) (x : ℤ) (e : (s:ℤ) ≤ x+1) :
    expect (sight s f l x) = (rangeHits f l (x+1-s).toNat s:ℝ)/s := by
  have g : (univ.filter fun b : Fin s => x ∈ mask f b.val l).card =
      rangeHits f l (x+1-s).toNat s := by
    apply card_bij (fun b _ => x-b.val)
    · intro b h
      have p := (mem_filter.mp h).2
      have j := translate f 0 b.val x l
      rw [zero_add] at j
      exact mem_filter.mpr ⟨j.mp p, by omega⟩
    · intro a _ b _ d
      exact Fin.ext (by omega)
    intro y h
    obtain ⟨k,t⟩ := mem_filter.mp h
    let b : Fin s := ⟨(x-y).toNat,by omega⟩
    have d : x-b.val=y := by unfold b; dsimp; omega
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,?_⟩,d⟩
    have j := translate f 0 b.val x l
    rw [zero_add,d] at j
    exact j.mpr k
  rw [expect,Fintype.card_fin,← g]
  simp [sight]

variable {t : Sample} {p : Panel t} {s : ℕ} {f : Bool} {ρ δ : ℝ} {x : ℤ}

def lowerRate (ρ δ : ℝ) := max 0 (ρ - 3*δ)

structure Accurate (t : Sample) (f : Bool) (ρ δ : ℝ) : Prop where
  pos : 0 ≤ ρ
  le : ρ ≤ 1
  tol : 0 < δ
  smooth : Smooth t f ρ δ

theorem Accurate.prob (g : Accurate t f ρ δ) (h : Prepared p)
    (big : t.span+4 ≤ s) (precise : 9 ≤ δ*s) (a : (s:ℤ) ≤ x+1) (b : x < p.line.len) :
    lowerRate ρ δ ≤ expect (sight s f p.line.chunks x) := by
  rw [count_sight s _ _ _ a,lowerRate,max_le_iff]
  have q := g.smooth.hits (x:=(x+1-s).toNat) g.pos g.le g.tol.le h big (by omega)
  have v := mul_le_mul_of_nonneg_left
    (show (4:ℝ) ≤ s by exact_mod_cast (show 4 ≤ s by omega)) g.tol.le
  have y : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  exact ⟨by positivity,(le_div_iff₀ y).mpr (by linarith only [q,v,precise])⟩

theorem Accurate.upper (g : Accurate t f ρ δ) (h : Prepared p) (long : t.span ≤ p.len) :
    (p.line.chunks.map (fun c => proxy f (.run c.m))).sum ≤
      (lowerRate ρ δ + 4*δ)*p.line.len := by
  obtain ⟨l,r,d⟩ := h.exactRow
  have z : report f (orient p.rev (input p)) = report f (input p) := by
    cases p.rev <;> simp [orient,report_rev]
  have y := (g.smooth _ _ p.fits long).1
  change report f (input p) ≤ _ at y
  rw [← z,p.width,report,selected_total,d.kept,Line.feed,List.map_map] at y
  exact y.trans (mul_le_mul_of_nonneg_right
    (by linarith only [show ρ - 3*δ ≤ lowerRate ρ δ from le_max_right _ _]) (by positivity))

end MaskRows
end

end Tiles

end HP3D.Profile.Runs
