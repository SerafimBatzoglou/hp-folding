module

public import CubicHP.LocalAssembly

/-! The two thresholds of SHIFT_DOUBLE §3 and explicit phase-uniform
offers. Here q is the number of omissions before accounting for the
spread of secondary witnesses over additional sites. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Rect

def sites (t : ℕ) :=
  if t = 0 then 2 else if t ≤ 3 then 3 else if t = 4 then 4 else
  if t ≤ 17 then t+3 else if t ≤ 19 then t+2 else (t+28)/3+6

def supply (t : ℕ) :=
  if t ≤ 1 then t+2 else if t ≤ 3 then 4 else if t = 4 then 5 else
  if t ≤ 17 then t+3 else if t ≤ 19 then 20 else (t+28)/3+4

theorem thresholds (t : ℕ) :
    sites t ≤ sites (t+1) ∧ supply t ≤ supply (t+1) := by
  constructor
  · unfold sites
    simp only [Nat.add_one_ne_zero,ite_false]
    split_ifs <;> omega
  · unfold supply; split_ifs <;> omega

theorem mono {u v : ℕ} (h : u ≤ v) :
    sites u ≤ sites v ∧ supply u ≤ supply v := by
  induction v, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ v _ ih =>
    exact ⟨ih.1.trans (thresholds v).1,ih.2.trans (thresholds v).2⟩

def Pattern (d q h y : ℕ) : Kind → Prop
  | .tip => (d = 2 ∨ h ≤ 4) ∧ h+1 ≤ y
  | .five => h = 2 ∧ 4 ≤ y
  | .seven => h = 3 ∧ 5 ≤ y
  | .longSingle => d = 2 ∧ 4 ≤ h ∧ h ≤ 28 ∧ h+2 ≤ y
  | .spare => d = 2 ∧ h+2 ≤ q ∧ h+3 ≤ y
  | _ => False

/-- Start at position a within the last sites(t)+1 available sites.
The threshold counts y mean y+1 secondary witnesses are available. -/
structure Bid (s t a q h : ℕ) (k : Kind) : Prop where
  reserve : k.kept ≤ a+1
  endAt : a+q = sites t
  positive : 0 < h
  early : h ≤ q
  late : Pattern ((s+a)%4) q h (supply t) k
  value : t + 3*q < k.gross h

theorem low {t : ℕ} (s : ℕ) (h : t ≤ 4) : ∃ a q m k, Bid s t a q m k := by
  rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,1,1,.tip,by constructor <;> simp [Kind.kept,sites,supply,Pattern,Kind.gross]⟩
  · exact ⟨1,2,2,.tip,by constructor <;> simp [Kind.kept,sites,supply,Pattern,Kind.gross]⟩
  · exact ⟨1,2,2,.five,by constructor <;> simp [Kind.kept,sites,supply,Pattern,Kind.gross]⟩
  · exact ⟨1,2,2,.five,by constructor <;> simp [Kind.kept,sites,supply,Pattern,Kind.gross]⟩
  · exact ⟨1,3,3,.seven,by constructor <;> simp [Kind.kept,sites,supply,Pattern,Kind.gross]⟩

theorem middle {t : ℕ} (s : ℕ) (l : 5 ≤ t) (u : t ≤ 17) :
    ∃ a q m k, Bid s t a q m k := by
  let a := 1 + (5 - s%4)%4
  have e : 1 ≤ a ∧ a ≤ 4 ∧ (s+a)%4 = 2 := by unfold a; omega
  have x : sites t = t+3 := by unfold sites; split_ifs <;> omega
  have y : supply t = t+3 := by unfold supply; split_ifs <;> omega
  let q := t+3-a
  by_cases b : a ≤ 2
  · refine ⟨a,q,q,.tip,?_⟩
    constructor <;> simp only [Kind.kept,Pattern,Kind.gross,q,x,y] <;> omega
  · refine ⟨a,q,q,.longSingle,?_⟩
    constructor <;> simp only [Kind.kept,Pattern,Kind.gross,q,x,y] <;> omega

theorem eighteen (s : ℕ) : ∃ a q m k, Bid s 18 a q m k := by
  let a := 1 + (5 - s%4)%4
  have e : 1 ≤ a ∧ a ≤ 4 ∧ (s+a)%4 = 2 := by unfold a; omega
  by_cases b : a = 1
  · refine ⟨a,19,19,.tip,?_⟩
    constructor <;> simp [Kind.kept,Pattern,Kind.gross,sites,supply] <;> omega
  · refine ⟨a,20-a,18-a,.spare,?_⟩
    constructor <;> simp [Kind.kept,Pattern,Kind.gross,sites,supply] <;> omega

theorem high {t : ℕ} (s : ℕ) (l : 19 ≤ t) : ∃ a q m k, Bid s t a q m k := by
  let a := 2 + (4 - s%4)%4
  have e : 2 ≤ a ∧ a ≤ 5 ∧ (s+a)%4 = 2 := by unfold a; omega
  have x : 21 ≤ sites t ∧ t < 3*(sites t-5)-28 ∧ sites t ≤ supply t+2 := by
    unfold sites supply
    split_ifs <;> omega
  let q := sites t-a
  let h := min (q-2) (sites t-5)
  refine ⟨a,q,h,.spare,?_⟩
  constructor <;> simp only [Kind.kept,Pattern,Kind.gross,h,q] <;> omega

theorem exists_bid (s t : ℕ) : ∃ a q h k, Bid s t a q h k := by
  rcases show t ≤ 4 ∨ (5 ≤ t ∧ t ≤ 17) ∨ t = 18 ∨ 19 ≤ t by omega with h|h|rfl|h
  · exact low s h
  · exact middle s h.1 h.2
  · exact eighteen s
  · exact high s h

end CubicHP.Ratio.LocalPlan.Rect
