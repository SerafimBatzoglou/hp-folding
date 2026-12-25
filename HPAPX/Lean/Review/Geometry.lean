import Review.Statement
import CubicHP.APXHardness

namespace HPReview
open CubicHP

theorem neighbors (u v : Site) : distance u v = 1 ↔ Adj u v := by
  simp only [Adj, dirs, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, distance]
  omega

variable {w : Bits}

def idx (w : Bits) : Idx (Direction.word w) ≃ Fin w.length :=
  finCongr (by simp [Direction.word])

theorem hAt (i : Idx (Direction.word w)) :
    (Direction.word w).get i = Letter.H ↔ w.get (idx w i) = 1 := by
  rw [List.get_eq_getElem]
  simp only [Direction.word,List.getElem_map]
  change (if w[(idx w i).val] = 1 then Letter.H else Letter.P) = Letter.H ↔ _
  split <;> simp_all <;> assumption

def asFold (p : Walk w.length) : Fold (Direction.word w) where
  pos i := p.site (idx w i)
  unique := p.distinct.comp (idx w).injective
  step i j h := (neighbors _ _).mp (p.unit (idx w i) (idx w j) h)

def asWalk (f : Fold (Direction.word w)) : Walk w.length where
  site i := f.pos ((idx w).symm i)
  distinct := f.unique.comp (idx w).symm.injective
  unit i j h := (neighbors _ _).mpr (f.step ((idx w).symm i) ((idx w).symm j) h)

theorem roundTrip (f : Fold (Direction.word w)) : asFold (w := w) (asWalk f) = f := by
  have eq : (asFold (w := w) (asWalk f)).pos = f.pos := by
    funext i
    simp [asFold,asWalk]
  have ext {u v : Fold (Direction.word w)} (h : u.pos = v.pos) : u = v := by
    cases u
    cases v
    congr
  exact ext eq

theorem scores (p : Walk w.length) :
    (asFold (w := w) p).score = contacts w p := by
  unfold Fold.score contacts
  rw [← Finset.sum_filter]
  refine Finset.sum_equiv (idx w) (fun i => by
    simp only [mem_hs,hAt,Finset.mem_filter,Finset.mem_univ,true_and]) ?_
  intro i _
  refine Finset.card_equiv (idx w) ?_
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_hs,hAt,neighbors]
  rfl

theorem encodings (p : Walk w.length) :
    Direction.encode (asFold (w := w) p) = describe p := by
  let f := asFold (w := w) p
  have same : Direction.moves f = List.ofFn (fun i : Fin (w.length-1) =>
      p.site ⟨i.val+1,by omega⟩ - p.site ⟨i.val,by omega⟩) := by
    unfold Direction.moves
    apply List.ext_getElem
    · simp [Direction.word]
    intro n a b
    rw [List.getElem_ofFn,List.getElem_ofFn]
    rfl
  change (Direction.moves f).flatMap Direction.triple = _
  unfold describe
  rw [← same]
  apply List.flatMap_congr
  intro d hd
  have l := Direction.legal f d hd
  simp [dirs] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end HPReview
