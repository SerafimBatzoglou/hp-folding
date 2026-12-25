import Review.Geometry

namespace HPReview
open CubicHP Direction

private theorem inverseAxis (a b c : Fin 2) (u : CubicHP.Site) (h : axis a b c = some u) :
    triple u = [a,b,c] := by
  have t : ∀ a b c : Fin 2, (axis a b c).map triple = some [a,b,c] ∨ axis a b c = none :=
    by decide
  have e := t a b c
  simp [h] at e
  exact e

theorem repack {y : Bits} {ds : List CubicHP.Site} (h : parse y = some ds) :
    pack ds = y := by
  induction y using parse.induct generalizing ds with
  | case1 => simp [parse] at h; subst ds; rfl
  | case2 a b c y ih =>
    cases e : axis a b c <;> cases r : parse y <;> simp [parse,e,r] at h
    subst ds
    simp only [pack,List.flatMap_cons,inverseAxis a b c _ e]
    rw [show List.flatMap triple _ = y from ih r]
    rfl
  | case3 => simp [parse] at h

theorem reencode {w : Word} {y : Bits} {f : Fold w} (h : decode w y = some f) :
    encode f = y := by
  cases e : parse y with
  | none => simp [decode,e] at h
  | some ds =>
    simp only [decode,e,Option.bind_eq_bind,Option.bind_some] at h
    split at h <;> try contradiction
    rename_i len
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    refine Eq.trans (congrArg pack ?_) (repack e)
    unfold moves
    apply List.ext_getElem
    · simp [len]
    intro i _ hi
    rw [List.getElem_ofFn]
    change (ds.take (i+1)).sum - (ds.take i).sum = ds[i]
    rw [← List.take_append_getElem hi,List.sum_append,List.sum_singleton,add_sub_cancel_left]

theorem descriptions (w y : Bits) :
    Machine.hp.feasible w y = true ↔ ∃ p : Walk w.length, describe p = y := by
  constructor
  · intro ok
    obtain ⟨f,e⟩ := decoded (w := word w) ok
    exact ⟨asWalk f, by rw [← encodings (w := w),roundTrip,reencode e]⟩
  · rintro ⟨p,rfl⟩
    rw [← encodings (w := w)]
    exact feasible _

end HPReview
