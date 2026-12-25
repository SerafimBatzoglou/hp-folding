module

public import SquareFold.DrawingFlat

/-! Scores count only fresh contacts, excluding the two input
anchors as a pair. A seam cannot be charged twice. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung
open Rung.Layer (onArms advance advance_inj point)

variable {f g : ℕ} {R d e : ℤ} {M : ℤ → Prop} {k l : ℕ}

structure Contact (path : ℤ → Site) (R : ℤ) (M : ℤ → Prop) (z : ℤ × ℤ) : Prop where
  lower : 0 ≤ z.1
  upper : z.2 ≤ R
  sep : z.1 + 1 < z.2
  fresh : 0 < z.1 ∨ z.2 < R
  a : M z.1
  b : M z.2
  near : Adj (path z.1) (path z.2)

def Fill.Pays (p : Fill f R) (M : ℤ → Prop) (k : ℕ) :=
  ∃ S : Finset (ℤ × ℤ), k ≤ S.card ∧ ∀ z ∈ S, Contact p.path R M z

theorem Fill.zero (p : Fill f R) (M : ℤ → Prop) : p.Pays M 0 :=
  ⟨∅,le_rfl,by simp⟩

namespace Tile
variable (t : Tile f g d e)

def place (R i : ℤ) := if i ≤ d then t.a.path i else t.b.path (R-i)

structure Earn (R : ℤ) (M : ℤ → Prop) (z : ℤ × ℤ) : Prop where
  fst : onArms d e R z.1
  snd : onArms d e R z.2
  hit : Contact (t.place R) R M z

def Pays (R : ℤ) (M : ℤ → Prop) (k : ℕ) :=
  ∃ S : Finset (ℤ × ℤ), k ≤ S.card ∧ ∀ z ∈ S, t.Earn R M z

variable (p : Fill g (R-d-e))

theorem keep {i : ℤ} (h : onArms d e R i) (c : d+e < R) :
    (t.wrap p).path i = t.place R i := by
  unfold place
  rcases h.2.2 with a|b
  · rw [ite_eq_left a]
    exact t.keepA _ a
  rw [ite_eq_right (by omega)]
  exact t.keepB _ b

theorem outer_earn {z : ℤ × ℤ} (hz : t.Earn R M z) (c : d+e < R) :
    Contact (t.wrap p).path R M z := by
  have a := hz.hit
  refine ⟨a.lower,a.upper,a.sep,a.fresh,a.a,a.b,?_⟩
  rw [t.keep p hz.fst c,t.keep p hz.snd c]
  exact a.near

theorem inner_earn {z : ℤ × ℤ} (hz : Contact p.path (R-d-e) (fun i => M (d+i)) z) :
    Contact (t.wrap p).path R M (advance d z) := by
  have := hz.lower
  have := hz.upper
  have := hz.sep
  have := hz.fresh
  have := t.a.len
  have := t.b.len
  refine ⟨?_,?_,?_,?_,hz.a,hz.b,?_⟩
  all_goals simp only [advance]
  all_goals try omega
  change Adj ((t.wrapTrail p).path _) ((t.wrapTrail p).path _)
  rw [t.keepP _ (by omega) (by omega),t.keepP _ (by omega) (by omega),
    show d+z.1-d=z.1 by omega,show d+z.2-d=z.2 by omega]
  exact offset_adj _ _ hz.near

theorem wrap_pays (c : d+e < R) (a : t.Pays R M k)
    (b : p.Pays (fun i => M (d+i)) l) : (t.wrap p).Pays M (k+l) := by
  obtain ⟨S,hs,ps⟩ := a
  obtain ⟨T,ht,pt⟩ := b
  have dis : Disjoint S (T.image (advance d)) := by
    rw [Finset.disjoint_left]
    intro z h j
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp j
    have a := (ps _ h).fst.2.2
    have b := (ps _ h).snd.2.2
    simp only [advance] at a b
    have := (pt _ hu).lower
    have := (pt _ hu).upper
    have := (pt _ hu).sep
    have := (pt _ hu).fresh
    omega
  refine ⟨S ∪ T.image (advance d),?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (advance_inj d)]
    omega
  intro z h
  rcases Finset.mem_union.mp h with a|b
  · exact t.outer_earn p (ps _ a) c
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp b
  exact t.inner_earn p (pt _ hu)

theorem with_rung (moved : 0 < d ∨ 0 < e)
    (a : M d) (b : M (R-e)) (S : Finset (ℤ × ℤ)) (extra : ∀ z ∈ S, t.Earn R M z)
    (no : (d,R-e) ∉ S) : t.Pays R M (S.card + point (R-d-e)) := by
  have := t.a.len
  have := t.b.len
  unfold point
  split
  · refine ⟨insert (d,R-e) S,by rw [Finset.card_insert_of_notMem no],?_⟩
    intro z h
    rcases Finset.mem_insert.mp h with rfl|h
    · refine ⟨?_,?_,?_,?_,?_,?_,a,b,?_⟩
      all_goals simp only [onArms]
      all_goals try omega
      rw [place,ite_eq_left le_rfl,place,ite_eq_right (by omega),show R-(R-e)=e by omega,
        t.endA,t.endB]
      exact offset_adj _ _ (rung _)
    exact extra _ h
  exact ⟨S,le_rfl,extra⟩

end Tile
end SquareFold.Drawing
