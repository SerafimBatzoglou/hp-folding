module
public import TriAPX.FrontLayout

/-! The whole third sector, including all local disks, is inserted
forwards. Every tag above 64 comes from that sector. -/
@[expose] public section
namespace TriAPX.DiskLabels.Layout
open Slots Triples
variable {k : ℕ} {D : DiskLabels} {C : Catalog D} {α : Type} (L : Layout C α)
  (S : GuardScale k)

def suffixKey : Inlay.Key α C.Id (Fin (4*1)) × Bool →
    Inlay.Key (Inlay.Key α Bool (Fin (4*k))) C.Id (Fin (4*1)) × Bool
  | (.inl a,t) => (.inl (.inl a),t)
  | (.inr x,t) => (.inr x,t)

def suffix : L.host.Insert (L.addFrames S).host where
  start := S.span
  rev := false
  key := suffixKey
  room := le_rfl
  tag := by rintro ⟨a|x,t⟩ <;> rfl
  place := by
    rintro ⟨a|⟨x,r⟩,t⟩
    · change ((S.span+L.outer.pos (a,t) : ℕ) : ℤ) = (S.span : ℤ) + _
      simp only [Bool.false_eq_true,ite_false,Nat.cast_add]
      rfl
    change ((S.span+L.start x+(L.inlay.localText x).pos (r,t) : ℕ) : ℤ) = _
    simp only [Bool.false_eq_true,ite_false]
    change _ = (S.span : ℤ) + ((L.start x+(L.inlay.localText x).pos (r,t) : ℕ) : ℤ)
    omega

theorem suffixOnly (z) (high : 64 < (L.addFrames S).host.tag z) :
    ∃ a, z = (L.suffix S).key a := by
  rcases z with ⟨(a|⟨b,r⟩)|x,t⟩
  · exact ⟨(.inl a,t),rfl⟩
  · have h := (S.range b (r,t)).2
    have : GuardScale.base b ≤ 32 := by unfold GuardScale.base; split <;> decide
    change 64 < (S.unit b).frameText.tag (r,t) at high
    omega
  exact ⟨(.inr x,t),rfl⟩

variable [Fintype α]

theorem suffixGap (high : ∀ a, 64 < L.outer.tag a) :
    ((L.suffix S).lo.val : ℤ) - (L.front S high).second.I.hi.val = 2*S.d :=
  L.crownGap S high

theorem triples :
    Fintype.card (Inlay.Key (Inlay.Key α Bool (Fin (4*k))) C.Id (Fin (4*1)) × Bool) =
    2*Fintype.card α + 16*k + 8*∑ h, C.count h := by
  rw [Inlay.count,C.card]
  simp only [Inlay.Key,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

end TriAPX.DiskLabels.Layout
