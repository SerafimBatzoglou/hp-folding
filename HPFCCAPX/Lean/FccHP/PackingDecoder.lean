module

public import FccHP.CompareNames

/-! The decoder always produces an edge-disjoint triangle packing.
Its quantitative estimate still needs a bound on endpoint flags. -/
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

variable [DecidableEq V]

def decode (G : Tripartite V g) (code : V → Fin p → Bits bits)
    (pos : 0 < bits) (points : ℕ → Site) : Selection g :=
  G.best ((G.family code).candidate pos points)

theorem valid (G : Tripartite V g) (code : V → Fin p → Bits bits)
    (pos : 0 < bits) (points : ℕ → Site) : G.Packing (G.decode code pos points) :=
  G.best_packing _

theorem unflagged (ok : G.Consistent code layout f W)
    (found : (G.family code).Recovered pos layout f B)
    (good : i ∉ B)
    (safe : ∀ x : Endpoint g p, uses ((G.family code).candidate pos f.coord) i x.1 → x ∉ W) :
    ∃ l r, G.verified ((G.family code).candidate pos f.coord) i = some (l,r) := by
  obtain ⟨a,b,eq,m,near⟩ := found.1 i good
  obtain ⟨l,rfl⟩ := ab_decode m.ab
  obtain ⟨r,rfl⟩ := bc_decode m.bc
  refine ⟨l,r,verified_iff.mpr ⟨eq,compare_names ok m near ?_ ?_ ?_⟩⟩
  · exact fun _ => safe _ (.inl rfl)
  · exact fun _ => safe _ (.inr ⟨_,_,eq,.inl rfl⟩)
  · exact fun _ => safe _ (.inr ⟨_,_,eq,.inr rfl⟩)

theorem recovery_loss (ok : G.Consistent code layout f W)
    (found : (G.family code).Recovered pos layout f B) :
    (g-(G.decode code pos f.coord).size)*p ≤ 3*(B.card + W.card) := by
  obtain ⟨E,bound,survive⟩ := charge found W
  refine le_trans ?_ (Nat.mul_le_mul_left 3 bound)
  apply loss (G := G) (c := (G.family code).candidate pos f.coord)
  · intro i m
    exact unflagged ok found (survive i m).1 (survive i m).2
  intro i j m n ne l r l' r' a b
  have sep := found.2 i j (survive i m).1 (survive j n).1 ne _ _ _ _ a b
  exact ⟨sep.1,sep.2.2.2⟩

theorem deficit_to_packing (G : Tripartite V g) (code : V → Fin p → Bits bits)
    (pos : 0 < bits) (f : Fold ((G.family code).word pos)) (R T : ℕ)
    (big : 10^12*Alphabet.radius bits ≤ R) (align : 100*R ≤ T) :
    G.Packing (G.decode code pos f.coord) ∧
    ∃ n, Family.Loss bits g R T f n ∧
      ∀ W, G.Consistent code ((G.family code).layout pos) f W →
        (g-(G.decode code pos f.coord).size)*p ≤ 3*(n+W.card) := by
  obtain ⟨B,bound,found⟩ := (G.family code).recovery pos f R T big align
  exact ⟨G.valid code pos _,B.card,bound,fun _ ok => recovery_loss ok found⟩

end Tripartite
end FccHP
