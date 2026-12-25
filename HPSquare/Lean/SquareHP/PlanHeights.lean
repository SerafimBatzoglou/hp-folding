module

public import SquareHP.ProgramShapes

/-! Derive the geometric alternatives from the literal kind lookup
    including the case where two pieces have equal radii. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan
open Draw
variable (P : Plan) {l k r : ℕ} {p : Site}

def overhang (l k : ℕ) (p : Site) : Prop :=
  ∃ j last, P.size.kind l k = .active j last ∧
    let z := P.z l j
    let L := (P.axisX l k:ℤ)+setback z last
    L ≤ p.1 ∧ p.1 ≤ L+z+1 ∧ -((P.rise:ℤ)+z+1) ≤ p.2 ∧ p.2 ≤ 4+P.rise+z+1

theorem profile (H : P.Scaled) (h : Program.Block l) (row : r ≤ 4) (u : P.placed l k r p) :
    (shallow P.rise p → (P.axisX l k:ℤ) ≤ p.1 ∧ p.1 ≤ P.axisX l (k+1)) ∧
    (¬band p → ∃ a, k = P.place l a) ∧
    (¬shallow P.rise p → P.overhang l k p) := by
  have e : P.axisX l (k+1) = P.axisX l k + P.dist l 2 (P.size.kind l k) := P.timer_next l 2 k
  rw [e]
  have pos : 0 < P.rise := by unfold rise; omega
  change P.stencil l (P.size.kind l k) r (localize (P.timer l) k p) at u
  generalize eq : P.size.kind l k = t at u ⊢
  cases t with
  | active j last =>
    obtain ⟨m,v⟩ := P.from_kind l eq
    obtain ⟨_,a,b⟩ := P.active_data l H h m last
    have g := Draw.active_bounds (r := r) (h := P.rise) a b u
    refine ⟨fun lo => ?_,fun _ => ⟨_,v⟩,fun _ => ⟨j,last,eq,?_⟩⟩
    · have := g.near lo
      change 0 ≤ p.1-(P.axisX l k:ℤ) ∧ p.1-(P.axisX l k:ℤ) ≤ 118 at this
      change _ ∧ p.1 ≤ (↑(P.axisX l k + 118:ℕ):ℤ)
      omega
    obtain ⟨_,w,y⟩ := g
    dsimp only [localize] at w y ⊢
    unfold axisX
    omega
  | code j t =>
    have m := P.size.kind_ok l k
    rw [eq] at m
    obtain ⟨v,_,z⟩ := m
    have b := P.size.V_bounds v t
    have g := mark_bounds (h := P.rise) (r := r) (P.size.legal_V v t).1 u
    obtain ⟨_,w,y⟩ := g
    dsimp only [localize] at w y
    refine ⟨fun _ => ?_,fun _ => ⟨number j t,z⟩,?_⟩
    · change _ ∧ p.1 ≤ (↑(P.axisX l k + (P.size.V j t).toNat:ℕ):ℤ)
      unfold axisX
      omega
    intro tall
    apply (tall _).elim
    unfold shallow rise Size.wNat
    omega
  | plain | link | move _ _ =>
      simp only [stencil] at u
      simp only [dist]
      have g := flat_bounds row u
      obtain ⟨w,y⟩ := g
      change band p at y
      have s : shallow P.rise p := by unfold band at y; unfold shallow; omega
      exact ⟨fun _ => by unfold projects localize at w; dsimp at w; unfold axisX; omega,
        fun q => (q y).elim,fun q => (q s).elim⟩

end SquareHP.Rails.Size.Plan
