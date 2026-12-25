module
public import Ratio.Read

/-! The interpreter gets the length of the gap list, the two tail
lengths, and random access to the actual gap sizes in polynomial time. -/
@[expose] public section
namespace Ratio.Cost
open Machine.Stack

variable {U V : Type} {x : U → Bits} {y : V → Bits} {l r : U → ℕ} {s : U → List ℕ}

def request (s : List ℕ) (i : ℕ) : ℕ := s[i]?.getD 0

structure Gaps (x : U → Bits) (s : U → List ℕ) : Prop where
  len : Num x (fun u => (s u).length)
  get : ∀ {V : Type} (g : V → U) {y : V → Bits} {i : V → ℕ},
    Writes y (fun v => x (g v)) → Num y i → Num y (fun v => request (s (g v)) (i v))

structure Parsed (x : U → Bits) (l : U → ℕ) (s : U → List ℕ) (r : U → ℕ) : Prop where
  first : Num x l
  gaps : Gaps x s
  last : Num x r

theorem Reads.parseTime (h : Reads x (fun u => spell (l u) (s u) (r u))) :
    Parsed x l s r := by
  have n : Num x (fun u => (s u).length) := h.count.pred.congr fun u => by simp
  constructor
  · exact (h.stopTime (.lit _ 0)).pred.congr fun _ => by rw [stop_first,Nat.add_sub_cancel]
  · refine ⟨n,?_⟩
    intro V g y i a j
    have read := h.via g a
    have prev := read.stopTime j
    have nxt := read.stopTime j.succ
    apply ((j.lt (n.via g a)).cond (nxt.sub prev).pred (.lit _ 0)).congr
    intro v
    by_cases b : i v < (s (g v)).length
    · simp [request,b,stop_gap _ _ _ _ b]
      omega
    · simp [request,b]
  · apply (h.len.sub (h.stopTime n)).congr
    intro u
    have := stop_last (l u) (r u) (s u)
    omega

theorem Gaps.via (h : Gaps x s) (g : V → U) (a : Writes y (fun v => x (g v))) :
    Gaps y (fun v => s (g v)) where
  len := h.len.via g a
  get := fun {_} j {_ _} src i => h.get (g ∘ j) (a.via j src) i

theorem Gaps.reverse (h : Gaps x s) : Gaps x (fun u => (s u).reverse) where
  len := h.len.congr fun _ => List.length_reverse.symm
  get := by
    intro V g y i a j
    have n := h.len.via g a
    have val := h.get g a (n.sub j.succ)
    apply ((j.lt n).cond val (.lit _ 0)).congr
    intro v
    by_cases b : i v < (s (g v)).length
    · have l : (s (g v)).length - (i v+1) < (s (g v)).length := by omega
      simp [request,b,l,List.getElem_reverse]
      congr 1
      omega
    · simp [request,b]

end Ratio.Cost
