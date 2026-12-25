module

public import CubicHP.Advance

/-! One connected physical trajectory over the entire logical packet.
    Nodes are indexed by actual return middles, edges by the widths
    and hit bits of the prescribed schedule. -/
@[expose] public section
namespace CubicHP.Graph
open Spell
variable {g M w : ℕ} {G : Graph g} {name : Vertex → Name M w}
  {f : Fold (G.word name)} {p : Fin g × Fin M}
  {t d : ℕ} {j u : Idx (G.word name)}

def Station (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (e : Fin g) (t : ℕ) (u : Idx (G.word name)) :=
  ∃ z : G.SupplyRow name e, z.level = t ∧
    ∃ i k, z.Frame f (2*g+e.val) i u k ∧ Clear f (210*(2*K w)+202) (f.pos u) ∧
    ∃ x y, x ≠ y ∧ vacant f i u k = {x,y} ∧ G.IsData name x ∧ G.IsData name y

inductive Corridor (G : Graph g) (name : Vertex → Name M w) (f : Fold (G.word name))
    (e : Fin g) : ℕ → ℕ → Idx (G.word name) → Prop
  | stop {t : ℕ} {u : Idx (G.word name)} (node : G.Station name f e t u) : Corridor G name f e t 0 u
  | step {t d : ℕ} {u v : Idx (G.word name)} {a : Gate} (node : G.Station name f e t u)
      (gate : (G.plan name e)[t]? = some a) (next : Row.Advance f u v a)
      (tail : Corridor G name f e (t+1) d v) : Corridor G name f e t (d+1) u

theorem Reference.corridor (pos : 0 < w) (h : G.Reference name p j)
    (c : Clear f (100000*K w) (f.pos j)) (node : G.Station name f p.1 t u)
    (lo : K w*p.2.val ≤ t) (hi : t+d ≤ K w*p.2.val+K w) :
    G.Corridor name f p.1 t d u := by
  induction d generalizing t u with
  | zero => exact .stop node
  | succ d ih =>
    have lt : t < (G.plan name p.1).length := by
      have bound := Nat.mul_le_mul_left (K w) p.2.isLt
      rw [Nat.mul_succ] at bound
      rw [plan,supplyPlan,schedule_length]
      omega
    obtain ⟨z,eq,i,k,b,extra⟩ := node
    obtain ⟨y,a,s⟩ := z.step (by rwa [eq])
    have step : y.level = t+1 := by rw [s.next,eq]
    obtain ⟨l,v,r,fr,_,cl,data⟩ := h.atRow pos c y (by omega) (by omega)
    have next : G.Station name f p.1 (t+1) v := ⟨y,step,l,r,fr,cl,data⟩
    have clk : a.width = 0 ∨ a.width = 2 :=
      gate_width (List.mem_of_getElem? s.entry)
    exact .step ⟨z,eq,i,k,b,extra⟩ (by rw [← eq]; exact s.entry)
      (s.advance b fr clk) (ih next (by omega) (by omega))

theorem Survives.corridor (pos : 0 < w) (h : G.Survives name f p) :
    ∃ j, G.Reference name p j ∧ G.Corridor name f p.1 (K w*p.2.val) (K w) j := by
  obtain ⟨_,j,r,c⟩ := h
  obtain ⟨z,eq,hit⟩ := r
  have ref : G.Reference name p j := ⟨z,eq,hit⟩
  obtain ⟨i,u,k,b,_,clear,data⟩ := ref.atRow pos c z eq.ge (by omega)
  obtain rfl := hit.det b.returnAt
  exact ⟨_,ref,ref.corridor pos c ⟨z,eq,i,k,b,clear,data⟩ le_rfl le_rfl⟩

theorem packet_path (G : Graph g) (name : Vertex → Name M w) (pos : 0 < w)
    (f : Fold (G.word name)) :
    ∃ bad : Finset (Fin g × Fin M), bad.card ≤ 10^37 * (K w)^6 * (f.deficit+g) ∧
      ∀ p, p ∉ bad → ∃ j, G.Reference name p j ∧
        G.Corridor name f p.1 (K w*p.2.val) (K w) j := by
  obtain ⟨bad,c,h⟩ := G.survival name f pos
  exact ⟨bad,c,fun p hp => (h p hp).corridor pos⟩

end CubicHP.Graph
