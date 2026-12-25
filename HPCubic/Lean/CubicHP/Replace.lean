module

public import CubicHP.Regions

/-! Preserve both ends of a long gap and replace only the middle.
The reserved region remembers its anchor interval, making the
result directly composable along the entire chain. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

def cutoff (m : ℕ) := 2 * volume m + Bank.cost (span m) + 1

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := Nat.succ_pos _

namespace Layout

variable {m n : ℕ} {v : Track} {A : Finset ℕ} (L : Layout m v A)
  {a b i j : ℕ}

theorem long_wire (w : Original v n) (le : b ≤ n) (p : a ∈ A) (q : b ∈ A)
    (gap : a + cutoff m ≤ b) :
    Wire (L.region a b) (L.place a) (L.place b) (b-a) (cutoff m) := by
  unfold cutoff at gap
  obtain ⟨i,ai,iv,lo,u⟩ := L.left w p (by omega)
  obtain ⟨j,jb,jv,hi,t⟩ := L.right w q (by omega) le
  have ij : i < j := by omega
  let g : L.bank.Gate := ⟨L.place i,u⟩
  let h : L.bank.Gate := ⟨L.place j,t⟩
  have li := (lo i ai.le le_rfl).1
  have lj := (hi j le_rfl jb.le).1
  have ne : g ≠ h := by
    intro e
    exact ij.ne (w.simple i (by omega) j (by omega) (L.inject li lj (congrArg Subtype.val e)))
  have P := L.local_wire w (by omega : i ≤ n) ai.le lo
  have Q := L.local_wire w le jb.le hi
  have align : Aligned (L.place i) (L.place j) (j-i) := by
    have r := aligned_track v w.step i (by omega)
    have s := aligned_track v w.step j (by omega)
    have l := L.place_parity i
    have t' := L.place_parity j
    unfold Aligned at *
    omega
  have M := L.bank.network.wire g h ne (j-i) (by omega) align
  have endpoints {x : Cell} (z : x ∈ L.bank.network.zone g h)
      (s : x ∈ L.bank.protectedSet) : x ∈ L.marks i j := by
    rcases L.bank.network.clear _ _ _ z s with e|e
    · exact ⟨i,le_rfl,ij.le,li,e⟩
    exact ⟨j,ij.le,le_rfl,lj,e⟩
  have left := P.append M (fun _ l r => L.marks_join w (by omega : j ≤ n) l
    (endpoints r (L.marks_protected l)))
  have both := left.append Q (by
    rintro x (l|l) r
    · exact L.marks_join w le (L.marks_sub le_rfl ij.le l) r
    exact L.marks_join w le (endpoints l (L.marks_protected r)) r)
  rw [show i-a+(j-i)+(b-j) = b-a by omega] at both
  refine both.mono ?_ (by unfold cutoff; omega)
  rintro x ((l|l)|l)
  · exact .inl (L.marks_sub le_rfl (by omega) l)
  · exact .inr ⟨g,h,⟨i,ai,by omega,li,rfl⟩,⟨j,by omega,jb,lj,rfl⟩,l⟩
  exact .inl (L.marks_sub (by omega) le_rfl l)

theorem gap_wire (w : Original v n) (le : b ≤ n) (p : a ∈ A) (q : b ∈ A)
    (gap : b = a+1 ∨ a + cutoff m ≤ b) :
    Wire (L.region a b) (L.place a) (L.place b) (b-a) (cutoff m) := by
  rcases gap with rfl|h
  · have t := w.step a (by omega)
    have same := L.together (L.nearby p t)
    have loc : L.Local a (a+1) := by
      apply L.loc_of_same p (by omega)
      intro i l r
      rcases (show i = a ∨ i = a+1 by omega) with rfl|rfl
      · rfl
      exact same
    exact (L.local_wire w le (by omega) loc).mono Set.subset_union_left
      (by have := cutoff_pos m; omega)
  exact L.long_wire w le p q h

end Layout
end CubicHP.Ratio.Grid
