module

public import FccHP.EndpointCode

/-! Apply the local coding guarantee exactly three times,
including the two outer references at distance up to 2F. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}
variable {B : Finset (Inner g p)} {W : Finset (Endpoint g p)}
  {D : Family bits p g} {pos : 0 < bits} {w : Word} {f : Fold w} {h : D.Layout pos w}
  {code : V → Fin p → Bits bits}
variable {layout : (G.family code).Layout pos w}

theorem symbols (m : (G.family code).Match i (abKey l) (bcKey r)) :
    G.symbol code (.inl i,false) = G.symbol code (.inr (abKey l),false) ∧
    G.symbol code (.inr (abKey l),true) = G.symbol code (.inr (bcKey r),false) ∧
    G.symbol code (.inl i,true) = G.symbol code (.inr (bcKey r),true) := by
  have eq := And.intro m.sameA (And.intro m.sameB m.sameC)
  simp only [Family.labels,abKey,bcKey,Family.outer_ab,Family.outer_bc] at eq
  simp only [symbol,name,ends_ab,ends_bc,Bool.false_eq_true,ite_false,ite_true]
  exact eq

theorem compare_names {l r : Inner g p}
    (ok : G.Consistent code layout f W)
    (m : (G.family code).Match i (abKey l) (bcKey r))
    (near : layout.Close f i (abKey l) (bcKey r))
    (ac : ∀ b, (.inl i,b) ∉ W)
    (ab : ∀ b, (.inr (abKey l),b) ∉ W)
    (bc : ∀ b, (.inr (bcKey r),b) ∉ W) :
    l.2 = i.2 ∧ r.2 = i.2 ∧ G.Forms i.1 l.1 r.1 := by
  obtain ⟨e₁,e₂,e₃⟩ := symbols m
  have le : Alphabet.radius bits ≤ 2*Alphabet.radius bits := by omega
  obtain ⟨a,li⟩ := ok _ _ (ac false) (ab false) (box_mono near.1 le) e₁
  obtain ⟨b,_⟩ := ok _ _ (ab true) (bc false) near.between e₂
  obtain ⟨c,ri⟩ := ok _ _ (ac true) (bc true) (box_mono near.2 le) e₃
  simp only [name,ends_ab,ends_bc,Bool.false_eq_true,ite_false,ite_true] at a b c
  exact ⟨li.symm,ri.symm,a,b,c⟩

end Tripartite
end FccHP
