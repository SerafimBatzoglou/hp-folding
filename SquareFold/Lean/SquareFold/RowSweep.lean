module

public import SquareFold.Statement

/-! A local description of a walk for the polynomial-time search.
At each height every input label is either still above the sweep,
present at a named column, or already below the sweep. -/
@[expose] public section
namespace SquareFold.Sweep
open SquareHP

structure Cell where
  below : Bool
  here : Bool
  x : ℕ
deriving DecidableEq, Repr

abbrev Row (w : Word) := Idx w → Cell
variable {w : Word} {H : ℕ} {r : ℕ → Row w} {p : Idx w → ℕ × ℕ}

def Consecutive (i j : Idx w) : Prop := i.val+1 = j.val ∨ j.val+1 = i.val

structure Proper (a : Row w) : Prop where
  disjoint : ∀ i, (a i).below → ¬ (a i).here
  unique : ∀ i j, (a i).here → (a j).here → (a i).x = (a j).x → i = j
  gap : ∀ i j, Consecutive i j → (a i).below → (a j).below ∨ (a j).here
  step : ∀ i j, Consecutive i j → (a i).here → (a j).here →
    (a i).x+1 = (a j).x ∨ (a j).x+1 = (a i).x

structure Link (a b : Row w) : Prop where
  next : ∀ i, (b i).below ↔ (a i).below ∨ (a i).here
  align : ∀ i j, Consecutive i j → (a i).here → (b j).here → (a i).x = (b j).x

structure Ready (r : ℕ → Row w) (H : ℕ) : Prop where
  start : ∀ i, ¬ (r 0 i).below ∧ ¬ (r 0 i).here
  finish : ∀ i, (r H i).below
  good : ∀ y, y ≤ H → Proper (r y)
  pair : ∀ y, y < H → Link (r y) (r (y+1))

structure Records (r : ℕ → Row w) (H : ℕ) (p : Idx w → ℕ × ℕ) : Prop where
  band : ∀ i, 0 < (p i).2 ∧ (p i).2 < H
  below : ∀ y, y ≤ H → ∀ i, (r y i).below ↔ (p i).2 < y
  here : ∀ y, y ≤ H → ∀ i, (r y i).here ↔ (p i).2 = y
  column : ∀ i, (r (p i).2 i).x = (p i).1

def sites (p : Idx w → ℕ × ℕ) (i : Idx w) : Site := ((p i).1,(p i).2)

theorem Ready.records (h : Ready r H) : ∃ p, Records r H p := by
  have existsY (i : Idx w) : ∃ y, y ≤ H ∧ (r y i).here = true := by
    by_contra no
    have clear (y : ℕ) (b : y ≤ H) : ¬(r y i).below := by
      induction y with
      | zero => exact (h.start i).1
      | succ y ih =>
        intro yes
        rcases ((h.pair y b).next i).mp yes with old|here
        · exact ih (by omega) old
        exact no ⟨y,by omega,here⟩
    exact clear H le_rfl (h.finish i)
  choose Y hit using existsY
  have band (i : Idx w) : 0 < Y i ∧ Y i < H := by
    obtain ⟨b,t⟩ := hit i
    constructor
    · by_contra! l
      rw [show Y i = 0 by omega] at t
      exact (h.start i).2 t
    by_contra! l
    rw [show Y i = H by omega] at t
    exact (h.good H le_rfl).disjoint i (h.finish i) t
  have later (i : Idx w) {u v : ℕ} (le : u ≤ v) (b : v ≤ H)
      (low : (r u i).below) : (r v i).below := by
    induction v, le using Nat.le_induction with
    | base => exact low
    | succ v _ ih => exact ((h.pair v b).next i).mpr (.inl (ih (by omega)))
  have mark (i : Idx w) {u v : ℕ} (lt : u < v) (b : v ≤ H)
      (here : (r u i).here) : (r v i).below :=
    later i lt b (((h.pair u (by omega)).next i).mpr (.inr here))
  refine ⟨fun i => ((r (Y i) i).x,Y i),band,?_,?_,fun _ => rfl⟩
  · intro y b i
    constructor
    · intro low
      by_contra! le
      exact (h.good _ (hit i).1).disjoint i (later i le (hit i).1 low) (hit i).2
    exact fun lt => mark i lt b (hit i).2
  intro y b i
  change _ ↔ Y i = y
  constructor
  · intro u
    rcases lt_trichotomy (Y i) y with l|e|g
    · exact ((h.good y b).disjoint i (mark i l b (hit i).2) u).elim
    · exact e
    exact ((h.good _ (hit i).1).disjoint i (mark i g (hit i).1 u) (hit i).2).elim
  rintro rfl
  exact (hit i).2

theorem Records.atRow (a : Records r H p) (i : Idx w) : (r (p i).2 i).here :=
  (a.here _ (a.band i).2.le i).mpr rfl

theorem Records.above (a : Records r H p) (h : Ready r H) {i j : Idx w}
    (t : Consecutive i j) : (p j).2 ≤ (p i).2+1 := by
  have b := (a.band i).2
  have lo := (a.below _ b i).mpr (Nat.lt_succ_self _)
  rcases (h.good _ b).gap _ _ t lo with v|v
  · exact ((a.below _ b j).mp v).le
  exact ((a.here _ b j).mp v).le

theorem Records.align (a : Records r H p) (h : Ready r H) {i j : Idx w}
    (t : Consecutive i j) (e : (p i).2+1 = (p j).2) : (p i).1 = (p j).1 := by
  have v := (h.pair _ (a.band i).2).align _ _ t (a.atRow i) (e.symm ▸ a.atRow j)
  rwa [e,a.column,a.column] at v

theorem Records.legal (a : Records r H p) (h : Ready r H) : SquareFold.legal w (sites p) := by
  constructor
  · intro i j eq
    simp only [sites,Prod.mk.injEq,Int.ofNat_inj] at eq
    have b := (a.band i).2.le
    refine (h.good _ b).unique i j (a.atRow i) ((a.here _ b j).mpr eq.2.symm) ?_
    rw [a.column,eq.2,a.column,eq.1]
  intro i j ij
  have t : Consecutive i j := .inl ij
  have u : Consecutive j i := .inr ij
  have l := a.above h t
  have r' := a.above h u
  simp only [unit,sites]
  rcases lt_trichotomy (p i).2 (p j).2 with lt|eq|gt
  · have := a.align h t (by omega)
    omega
  · have b := (a.band i).2.le
    have z := (h.good _ b).step i j t (a.atRow i) ((a.here _ b j).mpr eq.symm)
    rw [a.column,eq,a.column] at z
    omega
  have := a.align h u (by omega)
  omega

end SquareFold.Sweep
