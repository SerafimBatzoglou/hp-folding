module

public import CubicHP.StripBottom

/-! Number the h vertical columns along a zigzag. Each column contains
one primary and one secondary. Neighboring columns supply two more
edges in addition to the h vertical ones. -/
@[expose] public section
namespace CubicHP.Ratio.Double
open Weave

def prim (h i : ℕ) := if i%2 = 0 then i/2 else h-i/2
def sec (h i : ℕ) := if i%2 = 0 then h+2-i/2 else i/2

def upSite (i : ℕ) : Site := (((i+1)/2:ℕ),(i/2:ℕ),(i%2:ℕ))
def downSite (i : ℕ) : Site := (((i+1)/2:ℕ),(i/2:ℕ),1-((i%2:ℕ):ℤ))

def col (s : ℕ) := (s+1)/3
def nearCol (s : ℕ) := if s%3 = 1 then s/3+1 else s/3
def entry (h s : ℕ) : Edge := (prim h (col s),sec h (nearCol s))

/-- One of the two intervals flanking a turn. -/
def Anchor (n l r i : ℕ) := i ≤ n ∧ (i ≤ l ∨ n-r ≤ i)

variable {h i j s t : ℕ}

theorem prim_anchor (b : i < h) :
    Anchor h (last h false) (last h true) (prim h i) := by
  simp [Anchor,last,prim]
  split <;> omega

theorem sec_anchor (b : i < h) :
    Anchor (h+2) (last h true) (last h false) (sec h i) := by
  simp [Anchor,last,sec]
  split <;> omega

theorem prim_inj (a : i < h) (b : j < h) (e : prim h i = prim h j) : i = j := by
  unfold prim at e
  split_ifs at e <;> omega

theorem sec_inj (a : i < h) (b : j < h) (e : sec h i = sec h j) : i = j := by
  unfold sec at e
  split_ifs at e <;> omega

theorem columns (l : 4 ≤ h) (b : s < 3*h-2) :
    col s < h ∧ nearCol s < h ∧ col s ≤ nearCol s + 1 ∧ nearCol s ≤ col s + 1 := by
  unfold col nearCol
  split <;> omega

theorem entry_inj (l : 4 ≤ h) (a : s < 3*h-2) (b : t < 3*h-2)
    (e : entry h s = entry h t) : s = t := by
  obtain ⟨u,v,_⟩ := columns l a
  obtain ⟨w,z,_⟩ := columns l b
  have p := prim_inj u w (congrArg Prod.fst e)
  have q := sec_inj v z (congrArg Prod.snd e)
  unfold col at p
  unfold nearCol at q
  split_ifs at q <;> omega

theorem entry_not_bottom (l : 4 ≤ h) (b : s < 3*h-2) (x : s ≠ 3) :
    (entry h s).1 < h ∨ 0 < (entry h s).2 := by
  obtain ⟨a,c,_⟩ := columns l b
  have p : prim h (col s) = h → col s = 1 := by unfold prim; split <;> omega
  have q : sec h (nearCol s) = 0 → nearCol s = 1 := by unfold sec; split <;> omega
  have := (prim_anchor a).1
  have z : col s ≠ 1 ∨ nearCol s ≠ 1 := by
    unfold col nearCol
    split <;> omega
  simp only [entry]
  omega

theorem touches (a : i ≤ j+1) (b : j ≤ i+1) : Adj (upSite i) (downSite j) := by
  simp [upSite,downSite,Adj,dirs,Prod.mk_sub_mk]
  omega

namespace Tips
variable {u v : Clock} {x y : Line} {H : ℕ → Prop} (w : Tips h u v x y) (p : Series H h u v)
include w p

theorem prim_at (l : i < h) : strip h u v x y (u (prim h i)) = upSite i := by
  rw [atLeft p (p.primary.mono (prim_anchor l).1 le_rfl),left,prim]
  split
  · rw [(w.first p).forward (show i/2 ≤ last h false by simp [last]; omega)]
    simp [peg,upSite]; omega
  rw [(w.first p).reverse (show i/2 ≤ last h (!false) by simp [last]; omega)]
  simp [peg,upSite]
  omega

theorem sec_at (l : i < h) : strip h u v x y (v (sec h i)) = downSite i := by
  rw [w.atRight p (p.secondary.mono (Nat.zero_le _) (sec_anchor l).1),right,sec]
  split
  · rw [(w.second p).reverse (show i/2 ≤ last h (!true) by simp [last]; omega)]
    simp [peg,downSite]; omega
  rw [(w.second p).forward (show i/2 ≤ last h true by simp [last]; omega)]
  simp [peg,downSite]
  omega

end Tips
end CubicHP.Ratio.Double
