module

public import HP3D.Occupied

/-! Every approved transverse request can be carried out on the
same row. Repair only those requests which are denied. -/
@[expose] public section
namespace HP3D.Lower
open Grid FccHP Finset

def denied (n m : ℕ) (f : ℕ → Bool) := Scan.bits (fun i => m.testBit i && !f i) n

theorem asking_denied {i n m : ℕ} {f : ℕ → Bool} (h : i < n) :
    asking n (denied n m f) i = true ↔ asking n m i = true ∧ f i = false := by
  simp only [asking,denied,Scan.bit_eq _ h,Bool.and_eq_true,Bool.not_eq_true']
  tauto

namespace Row
variable (w : Row) {a : Gaps} {m : ℕ} {b : ℕ → ℤ} {f : ℕ → Bool}

def across (i : ℕ) := slot (w.port i) w.y (w.z-side w.y)
def takeWith (a : Gaps) (m : ℕ) (b : ℕ → ℤ) (f : ℕ → Bool) (i : ℕ) : Set Cell :=
  w.use (requests a m) b i ∪ {p | asking a.length m i ∧ f i ∧ p ∈ w.across i}

theorem use_slot {i : ℕ} {p : Cell} (u : p ∈ w.use a b i) :
    ∃ j, p ∈ w.owns j := by
  rcases u with ⟨_,e⟩|⟨_,e⟩ <;> exact ⟨_,e⟩

theorem transverse_sep {i j : ℕ} {p : Cell} (u : p ∈ w.use a b i) (v : p ∈ w.across j) :
    False := by
  obtain ⟨k,l⟩ := w.use_slot u
  have := (slot_unique l v).2.2
  have := side_ne w.face
  omega

theorem reservation (g : Allocation (requests a m) b) (f : ℕ → Bool) :
    Reserved w.pointAt (w.takeWith a m b f) a.length := by
  refine ⟨w.simple _,?_,?_⟩
  · rintro i _ j _ (e|⟨_,_,e⟩)
    · exact w.clear _ _ _ _ e
    exact slot_free _ _ _ _ _ _ w.face e
  rintro i l j r t p (e|⟨_,_,e⟩) (d|⟨_,_,d⟩)
  · exact w.disjoint g (by simpa using l) (by simpa using r) t.ne e d
  · exact w.transverse_sep e d
  · exact w.transverse_sep d e
  have z := (slot_unique e d).1
  unfold port line at z
  split at z <;> omega

theorem route_across (i : ℕ) (n : ℕ) (l : 2 ≤ n) :
    AtBoth n 5 (w.pointAt i) (w.pointAt (i+1)) (w.owns i ∪ w.across i) := by
  have g := transfer (w.port i) w.z w.face l
  have e : (w.pointAt i = pt (w.port i+side w.y) w.y w.z ∧
      w.pointAt (i+1) = pt (w.port i) w.y w.z) ∨
      (w.pointAt (i+1) = pt (w.port i+side w.y) w.y w.z ∧
      w.pointAt i = pt (w.port i) w.y w.z) := by
    have h := w.face
    rcases w.order i with ⟨d,c⟩|⟨d,c⟩ <;> rw [d,c] <;>
      unfold port side <;> rcases h with h|h <;> rw [h] <;>
      first | solve | left; constructor <;> congr 1 <;> omega
                    | right; constructor <;> congr 1 <;> omega
  rcases e with ⟨d,c⟩|⟨d,c⟩ <;> rw [d,c]
  · exact g
  exact g.flip

theorem with_spares (h : Ready a m) (g : Allocation (requests a m) b) (f : ℕ → Bool) :
    let d := denied a.length m f
    Schedule a w.pointAt (w.takeWith a m b f) (fun i => skipped a.length d i = false)
      (w.keep a d) := by
  refine w.requested (w.reservation g f) ?_ ?_ ?_ ?_
  · intro i hi t
    exact h.long _ hi ((Bool.and_eq_true _ _).mp ((asking_denied hi).mp t).1).1
  · intro i hi t
    exact h.next _ hi ((Bool.and_eq_true _ _).mp ((asking_denied (by omega)).mp t).1).1
  · exact fun _ hi e _ v => .inl (w.reserve_one hi e b m rfl v)
  intro i hi t
  by_cases u : asking a.length m i = true
  · have l := h.long _ hi ((Bool.and_eq_true _ _).mp u).1
    have z : f i = true := by
      by_contra! z
      exact t ((asking_denied hi).mpr ⟨u,by simpa using z⟩)
    refine ((w.route_across i _ l).mono ?_ le_rfl).1
    rintro p (v|v)
    · exact .inl (w.reserve_one hi (by omega) b m rfl v)
    exact .inr ⟨u,z,v⟩
  have l := w.edge g i (by simpa using hi)
  rw [requests_get,ite_eq_right u] at l
  exact l.mono (Set.insert_subset_insert (Set.insert_subset_insert Set.subset_union_left))
    le_rfl (Subset.refl _)

theorem placed_with (h : Ready a m) (g : Allocation (requests a m) b) (f : ℕ → Bool) :
    ∃ B, Placed a (region w.pointAt (w.takeWith a m b f) a.length)
      (w.pointAt 0) (w.pointAt a.length) (7*a.length) B ∧
      ∀ i ≤ a.length, site (w.pointAt i) ∉ B →
        ∃ j, i = j+1 ∧ m.testBit j ∧ f j = false := by
  obtain ⟨B,t,p⟩ := (w.with_spares h g f).assemble
  refine ⟨B,t.mono (Set.Subset.refl _) (by omega) (Subset.refl _),?_⟩
  intro i l n
  have k : skipped a.length (denied a.length m f) i := by
    by_contra! q
    exact n (p i l (by simp [keep,q]))
  cases i with
  | zero => contradiction
  | succ j =>
    rw [skipped,Bool.and_eq_true,asking_denied l] at k
    exact ⟨j,rfl,((Bool.and_eq_true _ _).mp k.1.1).1,k.1.2⟩

end Row
end HP3D.Lower
