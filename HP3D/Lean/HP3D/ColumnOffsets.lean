module

public import HP3D.ColumnTests

/-! Each lookup over a complete window of s columns has the certified rate for any bijective ordering of its s offsets. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Columns

open Returns

def lookup {k s : ℕ} (p : Mask k) (a : Gaps) (x : ℕ) (e : Fin s ≃ Fin s)
    (i : Fin s) := decide ((p.word a)[x+(e i).val]? = some true)

theorem countHits (l : List Bool) :
    (l.map (hit id)).sum = (l.countP id:ℝ) := by
  induction l with
  | nil => simp
  | cons y l ih => cases y <;> simp [ih,hit,add_comm]

theorem rate {k s : ℕ} (p : Mask k) (a : Gaps) (x : ℕ) (e : Fin s ≃ Fin s)
    (h : x+s ≤ span a) : frequency (lookup p a x e) = (hits p a x s:ℝ)/s := by
  let f := fun i : Fin s => decide ((p.word a)[x+i.val]? = some true)
  have t : List.ofFn f = ((p.word a).drop x).take s := by
    have z : (p.word a).length = span a := p.size _
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,List.length_drop,z]
      omega
    intro i j g
    simp only [List.length_ofFn] at j
    rw [List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    simp only [f,List.getElem?_eq_getElem (show x+i < (p.word a).length by omega)]
    cases (p.word a)[x+i]'(by omega) <;> decide
  rw [frequency,expect,Fintype.card_fin]
  congr 1
  rw [hits,← t,← countHits,List.map_ofFn,List.sum_ofFn]
  exact e.sum_comp (hit id ∘ f)

structure Window (t : Sample) (s : ℕ) where
  b : ℕ
  n : ℕ
  x : ℕ
  fits : b+n ≤ t.len
  space : x+s ≤ span (t.partWord b n)
  order : Fin s ≃ Fin s

variable {t : Sample} {s : ℕ}

def Window.sees (u : Window t s) {k : ℕ} (p : Mask k) :=
  lookup p (t.partWord u.b u.n) u.x u.order

theorem Window.subset (u : Window t s) (left : Bool) (i : Fin s) :
    u.sees (tripleMask left) i = true → u.sees pairMask i = true := by
  simp only [sees,lookup,decide_eq_true_eq]
  exact triple_pair _ _ _

def GoodWindows (t : Sample) (lo : ℕ) (δ : ℝ) :=
  ∀ s : ℕ, 2*t.span ≤ s → ∀ u : Window t s,
    (lo:ℝ)/1000 ≤ frequency (u.sees pairMask) + δ ∧
    ∀ left : Bool, max 0 ((4*(lo:ℝ)-1000)/3000) ≤ frequency (u.sees (tripleMask left)) + δ

theorem all_good {L : Limit} {lo hi : ℕ} (a : Covers L lo hi) (h : lo ≤ 1000)
    {δ : ℝ} (e : 0 < δ) : ∀ᶠ t in L.net, GoodWindows t lo δ := by
  filter_upwards [every_window a h e] with t g
  intro s q u
  have w := g _ _ _ _ u.fits q u.space
  simp only [Window.sees,rate _ _ _ _ u.space]
  exact ⟨w.1 _,fun _ => w.2 _⟩

end Columns

end
end HP3D.Profile.Runs
