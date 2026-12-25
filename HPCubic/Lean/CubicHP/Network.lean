module

public import CubicHP.Ramp

/-! A routing interface. The protected region may contain all the fixed
pieces of a folding. Pair regions may meet it only at the designated
endpoints. Extending the network through disjoint finite access paths
increases the common length threshold and turn budget by a constant. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

structure Network {I : Type} (p : I → Cell) (S : Set Cell) (k : ℕ) where
  zone : I → I → Set Cell
  clear : ∀ i j x, x ∈ zone i j → x ∈ S → x = p i ∨ x = p j
  apart : ∀ i j a b, i ≠ a → i ≠ b → j ≠ a → j ≠ b →
    ∀ x, x ∈ zone i j → x ∈ zone a b → False
  wire : ∀ i j, i ≠ j → ∀ n, k ≤ n → Aligned (p i) (p j) n → Wire (zone i j) (p i) (p j) n k

namespace Network

variable {I J : Type} {p : I → Cell} {S : Set Cell} {k : ℕ}
  (N : Network p S k) (f : J → I) (q : J → Cell) (T : Set Cell)
  (arm : J → Set Cell) (D : Finset Cell)

def extra (k v : ℕ) := v+k+v

structure Access {I J : Type} {p : I → Cell} {S : Set Cell} {k : ℕ}
    (_ : Network p S k) (f : J → I) (q : J → Cell) (T : Set Cell)
    (arm : J → Set Cell) (D : Finset Cell) : Prop where
  inj : Function.Injective f
  sub : T ⊆ S
  small : ∀ i, arm i ⊆ D
  inside : ∀ i, arm i ⊆ S
  start : ∀ i x, x ∈ arm i → x ∈ T → x = q i
  unique : ∀ i j x, x ∈ arm i → x ∈ arm j → i = j
  path : ∀ i, Reach (arm i) (q i) (p (f i))

variable {N f q T arm D}

theorem Access.last (a : N.Access f q T arm D) (i : J) : p (f i) ∈ arm i := by
  obtain ⟨n,_,h⟩ := a.path i
  rw [← h.finish]
  exact h.inside n le_rfl

theorem Access.joint (a : N.Access f q T arm D) {i j l : J} {x : Cell}
    (h : x ∈ arm i) (b : x ∈ N.zone (f j) (f l)) :
    (i = j ∨ i = l) ∧ x = p (f i) := by
  rcases N.clear _ _ _ b (a.inside i h) with e|e
  · have d := a.unique i j x h (e.symm ▸ a.last j)
    exact ⟨.inl d,d.symm ▸ e⟩
  have d := a.unique i l x h (e.symm ▸ a.last l)
  exact ⟨.inr d,d.symm ▸ e⟩

def extend (N : Network p S k) {f : J → I} {q : J → Cell} {T : Set Cell}
    {arm : J → Set Cell} {D : Finset Cell}
    (a : N.Access f q T arm D) : Network q T (extra k D.card) where
  zone i j := (arm i ∪ N.zone (f i) (f j)) ∪ arm j
  clear i j x hx ht := by
    rcases hx with (h|h)|h
    · exact .inl (a.start i x h ht)
    · rcases N.clear _ _ _ h (a.sub ht) with e|e
      · exact .inl (a.start i x (e.symm ▸ a.last i) ht)
      exact .inr (a.start j x (e.symm ▸ a.last j) ht)
    exact .inr (a.start j x h ht)
  apart i j l m il im jl jm x hx hy := by
    rcases hx with (h|h)|h <;> rcases hy with (g|g)|g
    · exact il (a.unique _ _ x h g)
    · exact (a.joint h g).1.elim il im
    · exact im (a.unique _ _ x h g)
    · exact (a.joint g h).1.elim (Ne.symm il) (Ne.symm jl)
    · exact N.apart _ _ _ _ (a.inj.ne il) (a.inj.ne im) (a.inj.ne jl) (a.inj.ne jm) x h g
    · exact (a.joint g h).1.elim (Ne.symm im) (Ne.symm jm)
    · exact jl (a.unique _ _ x h g)
    · exact (a.joint h g).1.elim jl jm
    · exact jm (a.unique _ _ x h g)
  wire i j ne n len par := by
    obtain ⟨r,hr,P⟩ := (a.path i).wire D (a.small i)
    obtain ⟨s,hs,Q⟩ := (a.path j).symm.wire D (a.small j)
    unfold extra at len
    have M := N.wire _ _ (a.inj.ne ne) (n-r-s) (by omega)
      (par.middle P.aligned Q.aligned (by omega))
    have W := (P.append M (fun _ h g => (a.joint h g).2)).append Q (by
      rintro x (h|h) g
      · exact (ne (a.unique _ _ x h g)).elim
      exact (a.joint g h).2)
    rw [show r+(n-r-s)+s = n by omega] at W
    exact W

end Network
end CubicHP.Ratio.Grid
