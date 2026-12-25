module

public import CubicHP.ArmPlan

/-! Piece-level reconstruction. A zero payment returns an ordinary
last marker with no credit. If the next piece borrows it, that
piece emits it again and starts at the earlier phase. -/
@[expose] public section
namespace CubicHP.Ratio

namespace Arm

def Free (xs : Tags) := ∃ rest : Tags, xs = rest ++ [.quiet false]

theorem Free.prepend {ys : Tags} (h : Free ys) (xs : Tags) : Free (xs++ys) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨xs++z,by simp⟩

def trim (xs : Tags) (b : ℕ) := xs.take (xs.length-b)

theorem Yield.lend {s p a k v b : ℕ} {xs : Tags} (y : Yield s p a k v xs)
    (size : k ≤ p) (l : b ≤ 1) (f : b = 1 → Free xs) :
    Yield s (p-b) a (k-b) v (trim xs b) ∧ b ≤ k ∧ b ≤ p := by
  obtain ⟨h,t,q,u⟩ := y
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · simp only [trim,Nat.sub_zero,List.take_length]
    exact ⟨⟨h,t,q,u⟩,by omega,by omega⟩
  obtain ⟨z,rfl⟩ := f rfl
  have len : (z++[Tag.quiet false]).length = z.length+1 := by simp
  have e : trim (z++[Tag.quiet false]) 1 = z := by
    rw [trim,len,Nat.add_sub_cancel,List.take_left]
  rw [e]
  simp only [total_append,show total Tag.net [.quiet false] = 0 by rfl,
    show total Tag.need [.quiet false] = 0 by rfl,Nat.add_zero] at q u
  exact ⟨⟨h.left,by omega,by omega,u⟩,by omega,by omega⟩

end Arm

namespace LocalPlan
open Suffix Mixed Arm
noncomputable section

theorem straight_free {r : Row} {i n : ℕ} (l : 0 < n)
    (v : value r i (straight n) = 0) : Free (tags r i (straight n)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [show straight (n+1) = .ordinary :: straight n by simp [straight,List.replicate_succ]] at v ⊢
    rw [value] at v
    rw [tags]
    rcases n with _|n
    · have e : ¬ r.direct i := by
        simp only [Action.gain,directPay] at v
        split at v <;> omega
      exact ⟨[],by simp [straight,tags,Action.tags,plainTag,e]⟩
    · exact (ih (by omega) (by omega)).prepend _

def longTags (c h : ℕ) : Tags :=
  List.replicate (c-1) (.quiet false) ++ [.double h false]

theorem long_ready {s c h : ℕ} (l : 2 ≤ c) (a : 8 ≤ h)
    (rank : (s+c-1)%4 = 2) : Ready s (longTags c h) := by
  have quiet (n : ℕ) : Ready s (List.replicate n (.quiet false)) := by
    induction n with
    | zero => exact Ready.nil s
    | succ n ih =>
      rw [show List.replicate (n+1) (Tag.quiet false) =
        List.replicate n (.quiet false) ++ [.quiet false] by
          rw [← List.replicate_one (a := Tag.quiet false),← List.replicate_add]]
      exact ih.append (Ready.quiet (s+_) false) rfl
  have eq : longTags c h =
      List.replicate (c-2) (.quiet false) ++ [.quiet false,.double h false] := by
    unfold longTags
    rw [show c-1 = (c-2)+1 by omega,List.replicate_add,List.append_assoc]
    rfl
  rw [eq]
  refine (quiet _).append (u := s+(c-2)) (Ready.two _ ?_ rfl) (by simp)
  simp only [Tag.Fits]
  omega

theorem long_total (f : Tag → ℕ) (z : f (.quiet false) = 0) (c h : ℕ) :
    Arm.total f (longTags c h) = f (.double h false) := by
  simp [Arm.total,longTags,z]

def borrowed (p : ℕ → Prop) (n u : ℕ) :=
  if 228 ≤ Double.size p n then 0 else reserve (prev p n) n u

def fragment (p : ℕ → Prop) (t : ℕ → ℕ) (n u : ℕ) : Tags :=
  if 228 ≤ Double.size p n then
    let c := Double.before (u/2)
    longTags c (Double.mass p n-c-2)
  else
    let a := key p t n u
    tags a.1 0 (select a)

variable {p : ℕ → Prop} {n u : ℕ}

theorem loan_size (p : ℕ → Prop) (n u : ℕ) : borrowed p n u ≤ u%2 := by
  unfold borrowed reserve
  split_ifs <;> omega

theorem fragment_spec (x : Suffix.Piece p (prev p n) n) (t : ℕ → ℕ) (u : ℕ) :
    let b := borrowed p n u
    let d := policy p t n u
    let ys := fragment p t n u
    Yield (u/2-b) (Double.size p n+b) (targets p (prev p n) n) (d.added+b) d.payment ys ∧
      (d.payment = 0 → Free ys) := by
  unfold borrowed policy Double.choose fragment
  dsimp only
  split
  · rename_i l
    have full := Double.whole (loan := 0) x (by decide) (by simpa [Double.size] using l) (u/2)
    let c := Double.before (u/2)
    let h := Double.mass p n - c - 2
    have offer : Double.Offer p (prev p n) n 0 (u/2) c h (n-Double.size p n) := full.1
    have pos : 0 < Double.pay h 32 (Double.size p n-c) := full.2.2
    have a := offer.large
    have b := offer.reserve
    have d := (Double.phase (u/2)).1.2.1
    change c ≤ 5 at d
    have e := offer.later
    have f := target_add p offer.inside.1.le offer.inside.2.le
    simp only [Nat.sub_zero,Nat.add_zero,Double.large]
    change Yield (u/2) _ _ c (Double.pay h 32 (Double.size p n-c)) (longTags c h) ∧
      (Double.pay h 32 (Double.size p n-c) = 0 → _)
    refine ⟨⟨long_ready b (by omega) offer.rank,?_,?_,?_⟩,by omega⟩
    · simp [longTags]; omega
    · rw [long_total _ rfl]
      simp only [Tag.net,Tag.credit,Tag.fee,Bool.false_eq_true,↓reduceIte,Double.pay] at pos ⊢
      omega
    · rw [long_total _ rfl]
      change h+4 ≤ _
      omega
  · rename_i h
    have m := shape x (by omega) u
    let a := key p t n u
    have e : a.1.len = Double.size p n + reserve (prev p n) n u := m.len t
    have y := m.yields t a.2
    have ph : a.2.val % 4 = (u/2-reserve (prev p n) n u)%4 := by
      simp [a,key,phase]
    have r := Yield.phase y ph
    have b := (selected a).bounds
    have := x.counts.1
    have := m.loan_le
    have l : 0 < Double.size p n := x.counts.1
    have eq : emitted (select a)-reserve (prev p n) n u + reserve (prev p n) n u =
        emitted (select a) := by omega
    simp only [decidePiece]
    rw [eq]
    refine ⟨r,?_⟩
    intro z
    have f := (selected a).free z
    change Free (tags a.1 0 (select a))
    rw [f]
    apply straight_free (by omega)
    rw [← f]
    exact z

end
end LocalPlan
end CubicHP.Ratio
