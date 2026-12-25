module

public import SquareHP.Visible
public import SquareHP.Panel

/-! In a band of height at least two, each contact has an endpoint with
    two opposite contacts. Both faces of that edge touch the backbone. -/
@[expose] public section
namespace SquareHP
open Flux

namespace Fold
variable {w : Word} (f : Fold w) {i j k : HPos w}

theorem flank_step {r : Idx w} (u : Internal r) {d : Site}
    (dir : d = f.fw r ∨ d = f.bw r) :
    f.Seen (left (f.pos r) (f.pos r+d)) ∧ f.Seen (left (f.pos r+d) (f.pos r)) := by
  rcases dir with rfl|rfl
  · rw [fw,add_sub_cancel,← f.at_index r]
    exact ⟨⟨r.val,u.2,.inl rfl⟩,⟨r.val,u.2,.inr rfl⟩⟩
  · rw [bw,add_sub_cancel,← f.at_index r]
    have e := Nat.sub_add_cancel u.1
    have l : r.val-1+1 < w.length := by omega
    exact ⟨⟨r.val-1,l,.inr (by rw [e])⟩,⟨r.val-1,l,.inl (by rw [e])⟩⟩

theorem flanked (u : Internal i.val) (a : f.graph.Adj i j) (b : f.graph.Adj i k)
    (opp : f.pos k.val - f.pos i.val = -(f.pos j.val - f.pos i.val)) :
    f.Flanked i j := by
  let d := f.pos j.val - f.pos i.val
  have hd : d ∈ dirs := (f.mem_mates.mp (show j.val ∈ f.mates i.val from a)).2.2
  have p := f.mate_dirs u (show j.val ∈ f.mates i.val from a)
  have q := f.mate_dirs u (show k.val ∈ f.mates i.val from b)
  rw [opp] at q
  have choices := (show ∀ t ∈ dirs, ∀ x ∈ dirs, ∀ y ∈ dirs,
      x ≠ y → t ≠ x → t ≠ y → -t ≠ x → -t ≠ y →
      (ccw t = x ∨ ccw t = y) ∧ (ccw (-t) = x ∨ ccw (-t) = y) by decide +kernel)
    d hd _ (f.fw_dir u) _ (f.bw_dir u) (f.distinct u) p.1 p.2 q.1 q.2
  have r := (f.flank_step u choices.1).2
  have s := (f.flank_step u choices.2).1
  rw [← corner _ hd] at r
  rw [corner _ (ccw_dir (dir_neg hd)),twice,neg_neg] at s
  have e : f.pos i.val + d = f.pos j.val := add_sub_cancel _ _
  rw [e] at r s
  exact ⟨r,s⟩

end Fold

namespace Rails.Size.Program.Aligned
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} {ι : Type} {I : Finset ι}
  {v : ι → ℕ → HPos B.schedule.tape.word} {lo hi l h : ℕ}
  (A : B.Aligned f I v lo hi) {i j : ι}
include A

theorem two_steps (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) {r : ℕ} (bot : lo ≤ r) (top : r+2 ≤ hi) :
    f.Flanked (v i r) (v i (r+1)) ∧ f.Flanked (v i (r+1)) (v i (r+2)) := by
  have a := A.edge i u r bot (by omega)
  have b := A.edge i u (r+1) (by omega) top
  have d := B.straight_through f low a b
    (by rw [A.row i u r bot (by omega),A.row i u (r+1) (by omega) (by omega)])
    (by rw [A.row i u (r+1) (by omega) (by omega),A.row i u (r+1+1) (by omega) top])
  have c : Internal (v i (r+1)).val := B.schedule.tape.capped _ (v i (r+1)).property
  have one := f.flanked c a.symm b (by rwa [neg_sub])
  have two := f.flanked c b a.symm (by rw [d,neg_sub])
  exact ⟨⟨one.2,one.1⟩,two⟩

theorem visible_strip (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) (bot : lo ≤ l) (top : h ≤ hi) (tall : l+2 ≤ h) :
    f.Visible (f.strip (v i) l h) := by
  apply f.visible_strip (p := v i) (l := l) (h := h) (fun r a b => A.edge _ u r (by omega) (by omega))
  intro r a b
  by_cases first : r = l
  · exact (A.two_steps low u (r := r) (by omega) (by omega)).1
  · have p := (A.two_steps low u (r := r-1) (by omega) (by omega)).2
    rwa [show r-1+1 = r by omega,show r-1+2 = r+1 by omega] at p

theorem visible (low : 672*(s.ceiling-f.score) < s.mobile)
    (u : i ∈ I) (w : j ∈ I) (bot : lo ≤ l) (top : h ≤ hi) (tall : l+2 ≤ h) :
    f.Visible (f.field (v i) (v j) l h) :=
  (A.visible_strip low u bot top tall).combine (A.visible_strip low w bot top tall) (· - ·)

end Rails.Size.Program.Aligned
end SquareHP
