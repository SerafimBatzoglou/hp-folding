module

public import CubicHP.Blocks

/-! A finite expansion tree from one distinct root label per active
    vertex. All scale parameters and alphabet changes are explicit. -/
@[expose] public section
namespace CubicHP.Code
variable {g w M n L S D Δ : ℕ} {α : Type} {G : Graph g} {u : Vertex → Fin n → α}

inductive Chain (G : Graph g) (w : ℕ) :
    (n L S D : ℕ) → {α : Type} → (Vertex → Fin n → α) → Prop where
  | root {L S D : ℕ} {α : Type} (a : Vertex → α)
      (distinct : ∀ x y : StreamPacket g 1, a (G.vertexAt x) = a (G.vertexAt y) →
        G.vertexAt x = G.vertexAt y) :
      Chain G w 1 L S D (fun v _ => a v)
  | step {n q L S T E D bound : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
      {u : Vertex → Fin n → α} {γ : α × Fin q → β}
      (prev : Chain G w n (q*L) S E u) (hq : 0 < q)
      (expand : Expands γ bound D) (size : 2*(2*(2*S)+1)^3 ≤ bound)
      (gap : 4*T+2000*K w*(q*L)+2000*K w*(q*L) ≤ S) (rate : 2*D ≤ E) :
      Chain G w (n*q) L T D (grow u γ)

theorem Chain.certify (chain : Chain G w n L S D u)
    (name : Vertex → Name M w) (pos : 0 < w) (f : Fold (G.word name))
    (deg : G.degreeBound Δ) (h : n*L=M) (hl : 0 < L) :
    Certified (streams g n) (refAt G name pos f h hl) S (symbol G u) G.tag D Δ := by
  induction chain with
  | root a distinct =>
    refine ⟨_,Finset.Subset.refl _,?_,by simp⟩
    exact fun x _ y _ _ e => Prod.ext (distinct x y e) (Subsingleton.elim _ _)
  | step prev hq expand size gap rate ih =>
    exact block_step h hq hl deg (ih (reblock h) (Nat.mul_pos hq hl)) expand size gap rate

end CubicHP.Code
