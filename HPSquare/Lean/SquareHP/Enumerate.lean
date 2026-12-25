module

public import SquareHP.Local
public import Mathlib.Data.Finset.Sort

/-! One simultaneous numbering for every row of an aligned family. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {ι : Type}

theorem enumerate (I : Finset ι) (u : I.Nonempty) (p : ι → ℕ) (inj : Set.InjOn p (↑I)) :
    ∃ e : ℕ → ι, (∀ k, e k ∈ I) ∧
      (∀ i ∈ I, ∃ k < I.card, e k = i) ∧
      (∀ i j, i < j → j < I.card → p (e i) < p (e j)) := by
  let J := I.image p
  have h : J.card = I.card := Finset.card_image_of_injOn inj
  let F := J.orderIsoOfFin h
  have each (k : Fin I.card) : ∃ i ∈ I, p i = (F k).val :=
    Finset.mem_image.mp (F k).property
  obtain ⟨i₀,hi⟩ := u
  let e := fun k : ℕ => if hk : k < I.card then (each ⟨k,hk⟩).choose else i₀
  have mem (k : ℕ) : e k ∈ I := by
    unfold e
    split
    next a => exact (each ⟨k,a⟩).choose_spec.1
    next => exact hi
  have value (k : ℕ) (hk : k < I.card) : p (e k) = (F ⟨k,hk⟩).val := by
    rw [show e k = (each ⟨k,hk⟩).choose by simp [e,hk]]
    exact (each ⟨k,hk⟩).choose_spec.2
  refine ⟨e,mem,?_,?_⟩
  · intro i a
    let z : J := ⟨p i,Finset.mem_image_of_mem _ a⟩
    let k := F.symm z
    refine ⟨k.val,k.isLt,inj (mem k.val) a ?_⟩
    rw [value _ k.isLt]
    exact congrArg Subtype.val (F.apply_symm_apply z)
  · intro i j ij hj
    rw [value _ (ij.trans hj),value _ hj]
    exact F.strictMono (show (⟨i,ij.trans hj⟩ : Fin I.card) < ⟨j,hj⟩ from ij)

variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {I : Finset ι} {v : ι → ℕ → HPos B.schedule.tape.word} {lo hi : ℕ}

structure Numbering (B : s.Program) (I : Finset ι) (v : ι → ℕ → HPos B.schedule.tape.word)
    (lo hi : ℕ) where
  atCol : ℕ → ι
  valid : ∀ k, atCol k ∈ I
  onto : ∀ i ∈ I, ∃ k < I.card, atCol k = i
  mono : ∀ r, lo ≤ r → r ≤ hi → ∀ i j, i < j → j < I.card →
    B.loc (v (atCol i) r) < B.loc (v (atCol j) r)

theorem Aligned.numbering (h : B.Aligned f I v lo hi) (order : lo ≤ hi) (u : I.Nonempty) :
    Nonempty (B.Numbering I v lo hi) := by
  obtain ⟨e,mem,all,lt⟩ := enumerate I u _ (h.rank_inj le_rfl order)
  exact ⟨⟨e,mem,all,fun r a b i j ij hj =>
    (h.order (mem i) (mem j) r a b).mp (lt i j ij hj)⟩⟩

theorem local_nonempty (B : s.Program) (f : Fold B.schedule.tape.word)
    (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l) :
    (B.centers f l).Nonempty := by
  obtain ⟨i,hi⟩ := B.some_good f low
  exact ⟨_,B.includes_global f hi h⟩

end SquareHP.Rails.Size.Program
