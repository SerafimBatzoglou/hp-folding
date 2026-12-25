module
public import TriAPX.DiagramTime

/-! Decide the exact short-word predicate by using full masks and
checking the interval and split conditions on matched pairs. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset Code

def across (a b c : ℕ) (D : Pairs) :=
  ∀ e ∈ D, a ≤ e.1 ∧ e.1 < b ∧ b ≤ e.2 ∧ e.2 < c

def testCut {n : ℕ} (v : Tile n) (a b c : ℕ) :=
  a < b → b < c → ∀ D ∈ diagrams (range n), across a b c D →
    Fits v v D → 16 * D.card < c-a

theorem cuts_iff {n : ℕ} (v : Tile n) :
    (∀ a ∈ range n, ∀ b ∈ range n, ∀ c ∈ range (n+1), testCut v a b c) ↔ Pass v := by
  rw [pass_iff]
  constructor
  · intro t a b c ab bc cn D d sides
    have h : Chain D := d.strict
    exact t a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c
      (mem_range.mpr (by omega)) ab bc D (h.mem fun e m => by
        simp only [mem_range]; exact d.size e m) sides d.equal
  intro t a _ b _ c hc ab bc D hd sides fit
  refine t a b c ab bc (Nat.le_of_lt_succ (mem_range.mp hc))
    D ⟨?_,fit,(mem_filter.mp hd).2⟩ sides
  intro e m
  have s := members hd m
  simpa only [mem_range] using s

variable {U V R : Type} {k : U → R} {x : U → Tape} {n i : U → ℕ}
variable {l r : ∀ u, Mask (n u)} {a b c : U → ℕ} {v : ∀ u, Tile (n u)}

theorem MatchTime.across (h : MatchTime k x l r) (s : Count k x a)
    (t : Count k x b) (e : Count k x c) :
    Check k x (fun u => Program.across (a u) (b u) (c u) (matchesOf (l u) (r u))) := by
  apply h.all (fun u d => a u ≤ d.1 ∧ d.1 < b u ∧ b u ≤ d.2 ∧ d.2 < c u)
  intro W f z i j src y w
  have m := Pins.count_from t src
  exact (Check.le (Pins.count_from s src) y).and ((Check.lt y m).and
    ((Check.le m w).and (Check.lt w (Pins.count_from e src))))

theorem ShortLength.cut (h : ShortLength k x n) (y : Count k x (fun u => serial (v u)))
    (s : Count k x a) (t : Count k x b) (e : Count k x c) :
    Check k x (fun u => testCut (v u) (a u) (b u) (c u)) := by
  refine (Check.lt s t).imp ((Check.lt t e).imp ?_)
  apply h.all (fun u D => across (a u) (b u) (c u) D →
    Fits (v u) (v u) D → 16*D.card < c u-a u)
  intro W f z l r src m
  have p := Pins.count_from s src
  have q₀ := Pins.count_from e src
  have d := Pins.count_from y src
  exact (m.across p (Pins.count_from t src) q₀).imp
    ((m.fits (v := fun w => v (f w)) (w := fun w => v (f w)) d d).imp
      (Check.lt ((Count.const _ _ 16).mul m.size) (q₀.sub p)))

theorem ShortLength.pass (h : ShortLength k x n) (y : Count k x (fun u => serial (v u))) :
    Check k x (fun u => Pass (v u)) := by
  apply Check.iff _ (fun u => cuts_iff (v u))
  apply Check.interval h.length (fun u a => ∀ b ∈ range (n u), ∀ c ∈ range (n u+1),
    testCut (v u) a b c)
  intro W f z a src i
  have h₁ := h.pull src
  have y₁ := Pins.count_from y src
  apply Check.interval h₁.length (fun w b => ∀ c ∈ range (n (f w)+1),
    testCut (v (f w)) (a w).val b c)
  intro V g t b p j
  have h₂ := h₁.pull p
  have y₂ := Pins.count_from y₁ p
  have i₂ := Pins.count_from i p
  apply Check.interval h₂.length.succ
    (fun w c => testCut (v (f (g w))) (a (g w)).val (b w).val c)
  intro L m d c e o
  have y₃ := Pins.count_from y₂ e
  have i₃ := Pins.count_from i₂ e
  have j₃ := Pins.count_from j e
  exact (h₂.pull e).cut (v := fun w => v (f (g (m w)))) y₃ i₃ j₃ o

end TriAPX.Program
