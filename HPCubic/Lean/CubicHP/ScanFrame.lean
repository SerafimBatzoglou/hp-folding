module

public import CubicHP.SmallFrame

/-! Exact witnesses on the long-piece alternative and on both
actual schedules at the selected meeting. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan
open Arm Suffix Mixed
noncomputable section

def spans (p : ℕ → Prop) (t : ℕ → ℕ) (n u : ℕ) :=
  if 228 ≤ Double.size p n then
    let c := Double.before (u/2)
    List.replicate (c-1) 1 ++ [Double.size p n-(c-1)]
  else widths (select (key p t n u))

def spanList (p : ℕ → Prop) (t : ℕ → ℕ) (n : ℕ) : List ℕ :=
  run p (fun j ds =>
    let u := incoming p t j
    ds.take (ds.length-borrowed p j u) ++ spans p t j u) [] n

variable {p : ℕ → Prop} {t : ℕ → ℕ} {N i j n c s h u : ℕ}

theorem Frame.plain (p : ℕ → Prop) (t : ℕ → ℕ) (N i c : ℕ) :
    Frame p t N i (i+c) (List.replicate c (.quiet false)) (List.replicate c 1) := by
  induction c generalizing i with
  | zero => exact .nil _
  | succ c ih =>
    rw [List.replicate_succ,List.replicate_succ,show i+(c+1) = i+1+c by omega]
    exact .cons (by decide) ⟨rfl,by simp⟩ (ih (i+1))

theorem long_supply (a : Double.Offer p i n 0 s c h j) (l : n ≤ N) :
    Supply p N (tally p i+(c-1)) (tally p n) h := by
  have b := a.inside
  have w := a.reserve
  have x := a.anchors
  have y := a.later
  have := delta (p := p) b.1.le
  have := delta (p := p) b.2.le
  have := tally.mono p l
  let z := tally p i+(c-1)+h+2
  have q : z < tally p j := by unfold z; omega
  have k : z < tally p N := by omega
  have e : primaryAt p N z < j := (tally.locate_lt k).mpr q
  have := (pos_rank k).2.2
  have := delta (p := p) e.le
  have := pos_lower (p := p) l le_rfl
  exact ⟨show z < tally p n by omega,show primaryAt p N z+(tally p n-z)+(h+4) ≤ _ by omega⟩

theorem long_frame (a : Double.Offer p i n 0 s c h j) (l : n ≤ N) (t : ℕ → ℕ) :
    Frame p t N (tally p i) (tally p n) (longTags c h)
      (List.replicate (c-1) 1 ++ [sites p i n-(c-1)]) := by
  have q := long_supply a l
  have := q.early
  have := delta (p := p) (a.inside.1.trans a.inside.2).le
  have eq : tally p i+(c-1)+(sites p i n-(c-1)) = tally p n := by omega
  apply (Frame.plain p t N (tally p i) (c-1)).append
  apply Frame.cons (by omega)
  · rw [eq]
    exact q
  rw [eq]
  exact .nil _

theorem fragment_frame (a : Suffix.Piece p (prev p n) n) (l : n ≤ N)
    (loan : borrowed p n u ≤ tally p (prev p n)) (t : ℕ → ℕ) :
    Frame p t N (tally p (prev p n)-borrowed p n u) (tally p n)
      (fragment p t n u) (spans p t n u) := by
  unfold borrowed at loan
  unfold borrowed fragment spans
  split
  · rename_i z
    have full := Double.whole (loan := 0) a (by decide) (by simpa [Double.size] using z) (u/2)
    have off : Double.Offer p (prev p n) n 0 (u/2) (Double.before (u/2))
        (Double.mass p n - Double.before (u/2) - 2) (n-Double.size p n) := full.1
    exact long_frame off l t
  rename_i z
  rw [ite_eq_right z] at loan
  exact (shape a (by omega) u).chosen_frame l loan (phase u _) t

theorem scan_frame (a : Balanced p N) (l : n ≤ N) (t : ℕ → ℕ) :
    Frame p t N 0 (tally p n) (reconstruct p t n) (spanList p t n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      rw [tally.zero]
      exact .nil _
    let i := prev p n
    let u := incoming p t n
    let b := borrowed p n u
    have piece := a.piece (by omega) l
    have lt : i < n := piece.lt
    have old := ih i lt (lt.le.trans l)
    obtain ⟨q,f⟩ := scan_yield a (lt.le.trans l) t
    have fuel : b ≤ u%2 := loan_size _ _ _
    have free : b = 1 → Free (reconstruct p t i) := fun e => f (show u%2 = 1 by omega)
    have used : b ≤ tally p i := by
      have count := ((scan a (Policy.menu (policy p t))).retains (lt.le.trans l)).1
      exact (q.lend count (by omega : b ≤ 1) free).2.2
    have eq : reconstruct p t n = trim (reconstruct p t i) b ++ fragment p t n u :=
      piece.run_eq _ _
    have eq' : spanList p t n = (spanList p t i).take ((spanList p t i).length-b) ++
        spans p t n u := piece.run_eq _ _
    rw [eq,eq']
    exact (old.lend (by omega) free).append (fragment_frame piece l used t)

open Circle
def frontWidth (w : Word) := spanList (primary w) (forward w) ((plans w).cut w)
def backWidth (w : Word) := spanList (opposite w) (backward w) ((plans w).other w)

theorem front_frame (w : Word) :
    let n := (plans w).cut w
    Frame (primary w) (forward w) n 0 (tally (primary w) n) (frontTags w) (frontWidth w) :=
  scan_frame (fun _ e => left_prefix (e.trans (show (plans w).cut w ≤ size w by
    have := (plans w).split w; omega))) le_rfl _

theorem back_frame (w : Word) :
    let n := (plans w).other w
    Frame (opposite w) (backward w) n 0 (tally (opposite w) n) (backTags w) (backWidth w) :=
  scan_frame (fun _ e => right_prefix (e.trans (show (plans w).other w ≤ size w by
    have := (plans w).split w; omega))) le_rfl _

end
end CubicHP.Ratio.LocalPlan
