module

public import CubicHP.Escape

/-! Reserve the active images in each index interval and the network
regions with both endpoints strictly internal to that interval. -/
@[expose] public section
namespace CubicHP.Ratio.Grid.Layout

variable {m n : ℕ} {v : Track} {A : Finset ℕ} (L : Layout m v A)
  {a b c d : ℕ} {x : Cell}

def marks (a b : ℕ) : Set Cell :=
  {x | ∃ i, a ≤ i ∧ i ≤ b ∧ L.Active i ∧ x = L.place i}

def middle (a b : ℕ) : Set Cell :=
  {x | ∃ i, a < i ∧ i < b ∧ L.Active i ∧ x = L.place i}

def region (a b : ℕ) : Set Cell :=
  L.marks a b ∪ {x | ∃ g h : L.bank.Gate, g.val ∈ L.middle a b ∧ h.val ∈ L.middle a b ∧
    x ∈ L.bank.network.zone g h}

theorem marks_sub (l : a ≤ b) (r : c ≤ d) : L.marks b c ⊆ L.marks a d := by
  rintro _ ⟨i,p,q,t,rfl⟩
  exact ⟨i,l.trans p,q.trans r,t,rfl⟩

theorem region_sub (l : a ≤ b) (r : c ≤ d) : L.region b c ⊆ L.region a d := by
  have sub : L.middle b c ⊆ L.middle a d := by
    rintro _ ⟨i,p,q,t,rfl⟩
    exact ⟨i,lt_of_le_of_lt l p,lt_of_lt_of_le q r,t,rfl⟩
  rintro _ (h|⟨i,j,p,q,t⟩)
  · exact .inl (L.marks_sub l r h)
  exact .inr ⟨i,j,sub p,sub q,t⟩

theorem marks_protected (h : x ∈ L.marks a b) : x ∈ L.bank.protectedSet := by
  obtain ⟨i,_,_,u,rfl⟩ := h
  exact L.protected_at u

theorem protected_region (h : x ∈ L.region a b) (p : x ∈ L.bank.protectedSet) :
    x ∈ L.marks a b := by
  have sub : L.middle a b ⊆ L.marks a b := by
    rintro _ ⟨i,l,r,u,rfl⟩
    exact ⟨i,l.le,r.le,u,rfl⟩
  rcases h with h|⟨g,k,l,r,z⟩
  · exact h
  rcases L.bank.network.clear _ _ _ z p with rfl|rfl
  · exact sub l
  exact sub r

theorem marks_join (w : Original v n) (le : c ≤ n)
    (h : x ∈ L.marks a b) (g : x ∈ L.marks b c) : x = L.place b := by
  obtain ⟨i,p,q,u,rfl⟩ := h
  obtain ⟨j,r,s,t,e⟩ := g
  have l := w.simple i (by omega) j (by omega) (L.inject u t e)
  rw [show i = b by omega]

theorem region_join (w : Original v n) (le : c ≤ n)
    (h : x ∈ L.region a b) (g : x ∈ L.region b c) : x = L.place b := by
  by_cases e : x ∈ L.bank.protectedSet
  · exact L.marks_join w le (L.protected_region h e) (L.protected_region g e)
  have diff {u t : L.bank.Gate} (p : u.val ∈ L.middle a b) (q : t.val ∈ L.middle b c) :
      u ≠ t := by
    rintro rfl
    obtain ⟨i,p₁,p₂,pi,ee⟩ := p
    obtain ⟨j,q₁,q₂,qj,ff⟩ := q
    have := w.simple i (by omega) j (by omega) (L.inject pi qj (ee.symm.trans ff))
    omega
  obtain ⟨i,j,p,q,s⟩ := h.resolve_left (fun r => e (L.marks_protected r))
  obtain ⟨u,t,r,l,z⟩ := g.resolve_left (fun r => e (L.marks_protected r))
  exact (L.bank.network.apart i j u t (diff p r) (diff p l) (diff q r) (diff q l) x s z).elim

theorem local_wire (w : Original v n) (le : b ≤ n) (lt : a ≤ b) (ok : L.Local a b) :
    Wire (L.marks a b) (L.place a) (L.place b) (b-a) (b-a) := by
  let p := fun i => L.place (a+i)
  refine ⟨p,⟨rfl,by simp [p,Nat.add_sub_of_le lt],?_,?_⟩,?_,steps_any _ _⟩
  · intro i hi
    exact ⟨a+i,by omega,by omega,(ok _ (by omega) (by omega)).1,rfl⟩
  · intro i hi
    obtain ⟨u,j⟩ := ok (a+i) (by omega) (by omega)
    have k := (ok (a+i+1) (by omega) (by omega)).2
    exact L.preserves u (k.trans j.symm) (w.step (a+i) (by omega))
  intro i hi j hj eq
  have l := (ok (a+i) (by omega) (by omega)).1
  have r := (ok (a+j) (by omega) (by omega)).1
  exact Nat.add_left_cancel (w.simple _ (by omega) _ (by omega) (L.inject l r eq))

end CubicHP.Ratio.Grid.Layout
