module

public import HP3D.SideRatesFull

/-! Transfer a local observable to the seven-symbol history circulation, including the small overrun at the right boundary. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

def past : Test := fun a i => decide (a.length ≤ i)

variable (L : Limit)

theorem negligible : L.rate past = 0 := by
  apply (Avg.test L past).unique
  apply (Avg.const L 0).on_input
  intro a i h
  simp [indicator,past,not_le.mpr h]

theorem compare (f g : Test) (k : ℕ)
    (h : ∀ a i, i+k < a.length → f a i = g a i) : L.rate f ≤ L.rate g := by
  have v := (Avg.test L past).shift 1 (by intro a i; simp [indicator]; split <;> norm_num) k
  rw [negligible L] at v
  have p := (Avg.test L g).add v
  rw [add_zero] at p
  refine (Avg.test L f).le p ?_
  intro a i _
  by_cases d : i+k < a.length
  · simp [indicator,past,not_le.mpr d,h a i d]
  simp only [indicator,past,decide_eq_true_eq,ite_eq_left (not_lt.mp d)]
  split_ifs <;> norm_num

theorem trim (f g : Test) (k : ℕ)
    (h : ∀ a i, i+k < a.length → f a i = g a i) : L.rate f = L.rate g :=
  le_antisymm (compare L f g k h) (compare L g f k (fun a i t => (h a i t).symm))

def index (b : Bool) (j : ℕ) := if b then 6-j else j
def sample (e : History.Edge) (b : Bool) (j : ℕ) : Label :=
  let l := Scan.read (e.val.1 ⟨index b j % 7,by omega⟩)
  if b then l.reverse else l

def text (a : Gaps) (b : Bool) := if b then a.reverse else a
def startAt (a : Gaps) (i : ℕ) (b : Bool) := if b then a.length-7-i else i

theorem from_input {a : Gaps} {i : ℕ} (h : i+6 < a.length) (b : Bool)
    (j : ℕ) (v : j ≤ 6) :
    sample (History.window a i) b j = mark (text a b) (startAt a i b+j) := by
  have w : index b j < 7 := by unfold index; split <;> omega
  rw [sample,History.symbol]
  simp only [Nat.mod_eq_of_lt w]
  cases b
  · rfl
  simp only [index,text,startAt,ite_true]
  rw [mark_rev (by omega),show a.length-1-(a.length-7-i+j) = i+(6-j) by omega]

theorem average (b : Bool) (j : ℕ) (v : j ≤ 6) (f : Test) (g : History.Edge → Bool)
    (h : ∀ a i, i+6 < a.length →
      g (History.window a i) = f (text a b) (startAt a i b+j)) :
    L.rate (oriented b f) = History.freq L g := by
  rw [← History.represents,← L.shift (oriented b f) (index b j)]
  apply trim L _ _ 6
  intro a i q
  rw [h a i q]
  cases b
  · rfl
  simp only [oriented,opposite,text,startAt,index,ite_true]
  rw [show a.length-1-(i+(6-j)) = a.length-7-i+j by omega]

end Local
end
end HP3D.Profile
