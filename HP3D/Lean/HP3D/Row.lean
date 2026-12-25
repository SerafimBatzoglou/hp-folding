module

public import HP3D.Stations

/-! Horizontal rows in either order. An exterior index of −1 or n
is available on a row of n gaps. A loan within the row uses the
slot of an HH step. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid

structure Allocation (a : Gaps) (loanTo : ℕ → ℤ) : Prop where
  near : ∀ i (h : i < a.length), 2 ≤ a[i] → loanTo i = (i : ℤ)-1 ∨ loanTo i = (i : ℤ)+1
  available : ∀ i (h : i < a.length), 2 ≤ a[i] →
    ∀ j (k : j < a.length), loanTo i = j → a[j] = 0
  unique : ∀ i (h : i < a.length), 2 ≤ a[i] →
    ∀ j (k : j < a.length), 2 ≤ a[j] → loanTo i = loanTo j → i = j

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ
  rev : Bool
  face : y = 0 ∨ y = 1

namespace Row

variable (w : Row) {a : Gaps} {b : ℕ → ℤ}

def along (i : ℤ) := if w.rev then w.x-i else w.x+i
def pointAt (i : ℕ) := pt (w.along i) w.y w.z
def line (i : ℤ) := if w.rev then w.x-i-1 else w.x+i
def port (i : ℤ) := w.line i + 1 - w.y
def owns (i : ℤ) := slot (w.port i) w.y w.z

def use (a : Gaps) (b : ℕ → ℤ) (i : ℕ) : Set Cell :=
  {p | (0 < a[i]?.getD 0 ∧ p ∈ w.owns i) ∨ (2 ≤ a[i]?.getD 0 ∧ p ∈ w.owns (b i))}

theorem distinct {i j : ℤ} {p : Cell} (u : p ∈ w.owns i) (v : p ∈ w.owns j) :
    i = j := by
  have e := (slot_unique u v).1
  unfold port line at e
  split at e <;> omega

theorem disjoint (h : Allocation a b) {i j : ℕ}
    (hi : i < a.length) (hj : j < a.length) (e : i ≠ j) {p : Cell}
    (r : p ∈ w.use a b i) (s : p ∈ w.use a b j) : False := by
  simp only [use,Set.mem_ofPred_eq,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at r s
  rcases r with ⟨li,r⟩|⟨li,r⟩ <;> rcases s with ⟨lj,s⟩|⟨lj,s⟩
  · have := w.distinct r s
    omega
  · exact (Nat.ne_of_gt li) (h.available _ hj lj _ hi (w.distinct s r))
  · exact (Nat.ne_of_gt lj) (h.available _ hi li _ hj (w.distinct r s))
  exact e (h.unique _ hi li _ hj lj (w.distinct r s))

theorem simple (n : ℕ) : Simple w.pointAt n := by
  intro i _ j _ e
  have q := congrFun e 0
  simp only [pointAt,px,along] at q
  split at q <;> omega

theorem clear (a : Gaps) (b : ℕ → ℤ) (i j : ℕ) : w.pointAt j ∉ w.use a b i := by
  rintro (⟨_,p⟩|⟨_,p⟩) <;> exact slot_free _ _ _ _ _ _ w.face p

theorem order (i : ℕ) :
    let x := w.line i
    (w.pointAt i = pt x w.y w.z ∧ w.pointAt (i+1) = pt (x+1) w.y w.z) ∨
    (w.pointAt (i+1) = pt x w.y w.z ∧ w.pointAt i = pt (x+1) w.y w.z) := by
  cases h : w.rev
  · left; simp [pointAt,line,along,h,add_assoc]
  right; simp [pointAt,line,along,h,sub_add_eq_sub_sub]

theorem neighbors (i : ℕ) : Step (w.pointAt i) (w.pointAt (i+1)) := by
  rcases w.order i with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  · simp [step_delta]; decide
  apply Step.symm; simp [step_delta]; decide

theorem reserve (h : Allocation a b) (i : ℕ) (hi : i < a.length) (l : 2 ≤ a[i]) :
    ∃ u, (u = w.line i - w.y ∨ u = w.line i + 1 - w.y) ∧
      w.use a b i = slot u w.y w.z ∪ slot (u+1) w.y w.z := by
  have e := h.near i hi l
  have r : w.port (b i) = w.port i - 1 ∨ w.port (b i) = w.port i + 1 := by
    unfold port line
    split <;> omega
  have k : w.use a b i = w.owns i ∪ w.owns (b i) := by
    ext p
    simp [use,hi,l,show 0 < a[i] by omega]
  rw [k,owns,owns]
  rcases r with r|r
  · refine ⟨w.port i - 1,.inl (by unfold port; omega),?_⟩
    rw [r,sub_add_cancel,Set.union_comm]
  exact ⟨w.port i,.inr rfl,by rw [r]⟩

theorem edge (h : Allocation a b) (i : ℕ) (hi : i < a.length) :
    Placed [a[i]] (edgeZone (w.pointAt i) (w.pointAt (i+1)) (w.use a b i))
      (w.pointAt i) (w.pointAt (i+1)) 5 {site (w.pointAt i),site (w.pointAt (i+1))} := by
  have eq : edgeZone (w.pointAt i) (w.pointAt (i+1)) (w.use a b i) =
      strip (w.line i) w.y w.z ∪ w.use a b i := by
    rcases w.order i with ⟨e,j⟩|⟨e,j⟩ <;> rw [e,j] <;>
      ext p <;> simp [edgeZone,strip] <;> tauto
  by_cases z : a[i] = 0
  · rw [z]
    apply (hh (w.neighbors i)).mono _ le_rfl (Finset.Subset.refl _)
    exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  rw [eq]
  by_cases s : a[i] = 1
  · have q : w.use a b i = w.owns i := by
      ext p
      simp [use,hi,s]
    rw [q,s]
    rcases w.order i with ⟨e,j⟩|⟨e,j⟩ <;> rw [e,j]
    · exact (single _ _ _ w.face).1
    exact (single _ _ _ w.face).2
  obtain ⟨u,r,q⟩ := w.reserve h i hi (by omega)
  rw [q]
  rcases w.order i with ⟨e,j⟩|⟨e,j⟩ <;> rw [e,j]
  · exact (loan _ u _ _ w.face r).1 _
  exact (loan _ u _ _ w.face r).2 _

theorem layout (h : Allocation a b) : Layout w.pointAt (w.use a b) a :=
  ⟨w.simple _,w.edge h,fun i _ j _ => w.clear _ _ i j,
    fun _ hi _ hj r _ s t => w.disjoint h hi hj (Nat.ne_of_lt r) s t⟩

def band (n : ℕ) : Set Cell := {p | p 2 = w.z ∧
  ((∃ i ≤ n, w.pointAt i = p) ∨ (w.y = 0 ∧ p 1 < 0 ∨ w.y = 1 ∧ 1 < p 1))}

theorem placed (h : Allocation a b) :
    Placed a (w.band a.length) (w.pointAt 0) (w.pointAt a.length) (5*a.length)
      (stations w.pointAt a.length) := by
  apply (w.layout h).assemble.mono _ le_rfl (Finset.Subset.refl _)
  rintro p (⟨i,hi,rfl⟩|⟨i,_,(⟨_,s⟩|⟨_,s⟩)⟩)
  · exact ⟨rfl,.inl ⟨i,hi,rfl⟩⟩
  · exact ⟨s.2.1,.inr s.2.2⟩
  exact ⟨s.2.1,.inr s.2.2⟩

end Row
end HP3D.Lower
