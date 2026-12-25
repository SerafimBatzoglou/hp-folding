module
public import TriAPX.ColoredSeries

/-! A single explicit word for all logical levels. Number the
disks before choosing their refined labels. The ordering depends
on the formula and the parity of the row, never on the disk sizes. -/
@[expose] public section
namespace TriAPX.Patch

namespace Single
variable (A : Single) {t p : ℕ} (level : Fin A.n → Fin t) (pos : 0 < p)

def colored : Single :=
  { A with period := 1, pos := Nat.zero_lt_one, palette := (A.colors level pos).palette }

theorem unchanged : (A.colored level pos).book.slot = A.book.slot := rfl

theorem paletteEq : (A.colored level pos).palette =
    ((A.colored level pos).colors level pos).palette := rfl

end Single

namespace GapParameters
variable (G : GapParameters) {v n t : ℕ} (F : Formula v n) (live : 1 ≤ n)
  (sorted : F.Sorted) (level : Fin n → Fin t)

def maxTag (t : ℕ) := 88+2*Code.palette+4*1*1*(t*G.period+1)
def multi := (G.host F live sorted).colored level G.positive

theorem tagBound : (G.multi F live sorted level).D.bound = G.maxTag t := rfl

def combined : Word := (G.multi F live sorted level).word

def realize (a : Assignment v) : Fold (G.combined F live sorted level) :=
  (G.multi F live sorted level).realize a

def read (f : Fold (G.combined F live sorted level)) : Assignment v :=
  (G.multi F live sorted level).decode f

theorem inventory :
    Isolated (G.combined F live sorted level) ∧
    0 < ceiling (G.combined F live sorted level) ∧
    ceiling (G.combined F live sorted level) ≤ upperRate (G.maxTag t)*n :=
  ⟨(G.multi F live sorted level).isolated,(G.multi F live sorted level).inventory⟩

theorem cost (a : Assignment v) :
    ceiling (G.combined F live sorted level) ≤
      (G.realize F live sorted level a).score+releaseRate (G.maxTag t)*(failures F a).card :=
  (G.multi F live sorted level).cost a

theorem simultaneous (bound : F.Bounded G.d) (ind : F.Independent level)
    (f : Fold (G.combined F live sorted level)) (j : Fin t) :
    (failures F (G.read F live sorted level f) ∩ fiberAt level j).card*G.period ≤
      (82*(ceiling (G.combined F live sorted level)-f.score)*G.period+
        968*(fiberAt level j).card)*G.d :=
  (G.multi F live sorted level).perLevel level G.positive bound ind
    ((G.host F live sorted).paletteEq level G.positive) f j

end GapParameters
end TriAPX.Patch
