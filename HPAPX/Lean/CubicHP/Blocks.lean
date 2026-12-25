module

public import CubicHP.Numbering
public import CubicHP.Rename

/-! Translate a single spatial descent to the actual word references.
    The parent's length qL is measured in packets. -/
@[expose] public section
namespace CubicHP.Code
variable {g n M L q w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {pos : 0 < w} {f : Fold (G.word name)}

def refAt (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) (h : n*L=M) (p : 0 < L) :=
  G.site name pos f ∘ Graph.locate (first h p)

theorem reblock (h : n*q*L=M) : n*(q*L)=M := (Nat.mul_assoc n q L).symm.trans h

theorem child_radius (h : n*q*L=M) (hq : 0 < q) (hl : 0 < L) (x : StreamPacket g n × Fin q) :
    refAt G name pos f h hl (number x) ∈ box (2000*K w*(q*L))
      (refAt G name pos f (reblock h) (Nat.mul_pos hq hl) x.1) := by
  rcases x with ⟨⟨b,s,e,i⟩,j⟩
  apply G.block_radius name pos f s e (Nat.mul_pos hq hl)
  all_goals
    simp only [first,number,finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_mul,
      Nat.mul_comm q i.val,← Nat.mul_assoc]
    have := Nat.mul_le_mul_right L j.isLt.le
    omega

variable {α β : Type} [DecidableEq α] [DecidableEq β] {Δ E D S T bound : ℕ}
  {u : Vertex → Fin n → α} {γ : α × Fin q → β}

theorem block_step (h : n*q*L=M) (hq : 0 < q) (hl : 0 < L) (deg : G.degreeBound Δ)
    (prev : Certified (streams g n) (refAt G name pos f (reblock h) (Nat.mul_pos hq hl))
      S (symbol G u) G.tag E Δ)
    (expand : Expands γ bound D) (size : 2*(2*(2*S)+1)^3 ≤ bound)
    (gap : 4*T+2000*K w*(q*L)+2000*K w*(q*L) ≤ S) (rate : 2*D ≤ E) :
    Certified (streams g (n*q)) (refAt G name pos f h hl) T
      (symbol G (grow u γ)) G.tag D Δ := by
  refine Certified.rename (s := streams g n ×ˢ Finset.univ) number number_inj (fun _ _ => mem_streams _) ?_
    (number_symbol G u γ) (number_tag G) ?_
  · rw [streams_card,Finset.card_product,streams_card,Finset.card_fin,Nat.mul_assoc (6*g)]
  · exact prev.step (G.reference_limit name pos f (first_inj _ _)) (G.tag_limit deg)
      expand size (fun x _ => child_radius h hq hl x) gap rate

end CubicHP.Code
