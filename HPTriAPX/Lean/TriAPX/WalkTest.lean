module
public import TriAPX.ParseTime

/-! Exact acceptance criterion for the binary fold decoder. -/
@[expose] public section
namespace TriAPX.Binary
open CubicHP.BinarySource CubicHP.Machine CubicHP.Machine.Stack Program Finset
variable {w : Word} {y : Candidate}

theorem path_eq (w : Word) (x : Candidate) :
    coords w (steps x (w.length-1)) = path w x := by
  funext ⟨j,h⟩
  unfold coords coordinate path
  induction j with
  | zero => simp
  | succ j ih =>
    have s : j < (steps x (w.length-1)).length := by
      rw [steps,List.length_ofFn]
      omega
    rw [← List.take_append_getElem s,List.sum_append,List.sum_singleton,
      sum_range_succ,ih (by omega)]
    simp [steps]

theorem info {f : Fold w} (h : decode w y = some f) :
    filled y (w.length-1) ∧ f.pos = path w y := by
  cases p : parse y with
  | none => simp [decode,p] at h
  | some ds =>
    have n : ds.length = w.length-1 := by
      by_contra c
      simp [decode,p,c] at h
    have v := parse_filled p
    rw [n] at v
    refine ⟨v,?_⟩
    have s := filled_parse v
    have l : (steps y (w.length-1)).length = w.length-1 := List.length_ofFn
    simp only [decode,s,Option.bind_eq_bind,Option.bind_some,dite_eq_left l] at h
    split at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact path_eq _ _
      contradiction
    contradiction

def passes (w : Word) (y : Candidate) :=
  filled y (w.length-1) ∧ ∀ i j : Idx w,
    (path w y i = path w y j → i = j) ∧ (i.val+1 = j.val → Adj (path w y i) (path w y j))

theorem accepts : passes w y ↔ ∃ f, decode w y = some f := by
  constructor
  · rintro ⟨h,t⟩
    have l : (steps y (w.length-1)).length = w.length-1 := List.length_ofFn
    have a : ∀ i j, coords w (steps y (w.length-1)) i = coords w (steps y (w.length-1)) j →
        i = j := by rw [path_eq]; exact fun i j => (t i j).1
    have b : ∀ i j : Idx w, i.val+1 = j.val →
        Adj (coords w (steps y (w.length-1)) i) (coords w (steps y (w.length-1)) j) := by
      rw [path_eq]; exact fun i j => (t i j).2
    simp only [decode,filled_parse h,Option.bind_eq_bind,Option.bind_some,dite_eq_left l,
      dite_eq_left a,dite_eq_left b]
    exact ⟨_,rfl⟩
  rintro ⟨f,e⟩
  obtain ⟨v,p⟩ := info e
  refine ⟨v,?_⟩
  rw [← p]
  exact fun i j => ⟨fun d => f.avoid d,f.step i j⟩

end TriAPX.Binary
