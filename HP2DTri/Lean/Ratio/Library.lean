module
public import Ratio.Offer
public import Mathlib.Data.Fintype.Sigma

/-! Certified local moves and common terminal status give the graph lift.
Offers can be in any order. No completeness or optimality of the graph
as a family of all possible folds is used. -/
@[expose] public section
namespace Ratio.Pack

structure Book where
  data : Row
  count : ℕ

namespace Tables
variable (T : Tables)

abbrev State := Σ i : Fin T.size, Fin (variants (T.states i.val))
abbrev cls (s : T.State) := s.1.val
abbrev window (s : T.State) := view (T.states s.1.val) s.2.val

def startOK := 0 < T.size ∧ 0 < variants (T.states 0)

def initial (h : T.startOK) : T.State := ⟨⟨0,h.1⟩,⟨0,h.2⟩⟩

def finalTest (s : ℕ) : Bool :=
  !(Nat.beq (field s 3 1) 1) ||
    (List.range (variants s)).all (fun i => (view s i).finalOK)

def concrete (h : T.startOK) : Graph T.State where
  start := T.initial h
  last s := terminal (T.states (T.cls s))
  edge s k t v := ∃ m, (T.window s).frame.Step (T.window t).frame k m v

def abstractGraph (book : Book) : Graph ℕ where
  start := 0
  last i := terminal (T.states i)
  edge i k j v := ∃ x, x < book.count ∧ Offer.src (book.data x) = i ∧
    kind (Offer.tag (book.data x)) = k ∧ Offer.dst (book.data x) = j ∧
    Offer.credit (book.data x) = v

structure Ready (book : Book) : Prop extends T.Checked where
  start : T.startOK
  initial : (view (T.states 0) 0).initialOK
  ends : Valid finalTest T.states T.size
  edges : Valid T.test book.data book.count

variable {T} {book : Book}

def Ready.physical (r : T.Ready book) : (T.concrete r.start).Physical where
  frame s := (T.window s).frame
  first := (-1,0)
  last _ := (1,0)
  start := Window.initial_ok r.initial
  stop s h := by
    have test := r.ends _ s.1.isLt
    have endAt : field (T.states s.1.val) 3 1 = 1 := h
    simp only [finalTest,endAt,Nat.beq_refl,Bool.not_true,Bool.false_or] at test
    exact Window.final_ok (List.all_eq_true.mp test _ (List.mem_range.mpr s.2.isLt))
  step _ _ _ _ h := h

def Ready.lift (r : T.Ready book) :
    Graph.Lift (T.concrete r.start) (T.abstractGraph book) where
  cls := T.cls
  start := rfl
  last _ h := h
  step s k j v h := by
    obtain ⟨x,hx,src,rfl,rfl,rfl⟩ := h
    obtain ⟨range,all⟩ := Bool.and_eq_true_iff.mp (r.edges _ hx)
    have i : s.2.val < variants (T.states (Offer.src (book.data x))) := by
      rw [src]
      exact s.2.isLt
    have one := List.all_eq_true.mp all _ (List.mem_range.mpr i)
    obtain ⟨bound,valid⟩ := r.toChecked.step one
    refine ⟨⟨⟨_,of_decide_eq_true range⟩,⟨_,bound⟩⟩,rfl,?_⟩
    rw [src] at valid
    exact valid

end Tables
end Ratio.Pack
