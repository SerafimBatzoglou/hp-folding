module
public import Ratio.Rate

/-! Certificate B. The function extend assigns each shorter node and
flag to just one parent. The tree may prune from a common prefix,
or dispatch an individual word for the component and reverse tests. -/
@[expose] public section
namespace Ratio
namespace Profiles

variable {ι α : Type} {G : Graph ι} (P : Profiles G α)

structure Layers where
  fresh : α → Bool
  base : fresh P.base = true
  next : ∀ k x, fresh (P.extend k x) = false
  /-- Dead nodes past the checked layers can have no claimed coordinates. -/
  transfer : P.Transfer 3 (fun k x =>
    price k (P.positive x) - if fresh x then left [k] else 0)

namespace Layers
variable {P} (L : Layers P)

def fee (k : Flag) (x : α) : ℤ :=
  price k (P.positive x) - if L.fresh x then left [k] else 0

def bill (w : Flags) := budget w - right w

theorem increment (k : Flag) (w : Flags) :
    bill (k::w) = L.fee k (P.node w) + bill w := by
  unfold bill fee
  rw [budget,P.node_tag]
  cases w with
  | nil => simp [node,L.base,budget,right]
  | cons a w =>
    rw [node,L.next,right]
    simp
    omega

include L in
theorem claim (w : Flags) (i : ι) (z : ℤ) (h : P.value (P.node w) i = some z) :
    ∃ s, G.Accept i w s ∧ z + bill w ≤ 3 * (s : ℤ) := by
  have r := P.sound (m := 3) (fee := L.fee) (total := bill) L.transfer
    (by simp [bill,budget,right]) L.increment w i z h
  simpa using r

/-- Each terminal obligation concerns one concrete word of flags. -/
inductive Covered (direct : Flags → Prop) : α → Flags → ℤ → Prop
  | pay {x u T i s z} : G.Path G.start u i s → P.value x i = some z →
      T ≤ 3 * (s : ℤ) + z → Covered direct x u T
  | leaf {u T} : direct u → Covered direct P.base u T
  | branch {x u T} : x ≠ P.base →
      (∀ k y, P.extend k y = x → Covered direct y (u ++ [k]) (T + L.fee k y)) →
      Covered direct x u T

theorem open_family {direct : Flags → Prop} {x : α} {u : Flags} {T : ℤ}
    (c : L.Covered direct x u T) (w : Flags) (hx : P.node w = x) :
    direct (u ++ w) ∨ ∃ s, G.Accept G.start (u ++ w) s ∧ T + bill w ≤ 3 * (s : ℤ) := by
  induction c generalizing w with
  | @pay x u T i s z pre entry pass =>
    obtain ⟨t,path,h⟩ := L.claim w i z (hx.symm ▸ entry)
    exact Or.inr ⟨s+t,pre.finish path,by omega⟩
  | leaf hd =>
    cases w with
    | nil => exact Or.inl (by simpa)
    | cons k w =>
      have hh := congrArg L.fresh hx
      rw [node,L.next,L.base] at hh
      contradiction
  | @branch x u T ne _ ih =>
    cases w with
    | nil => exact (ne hx.symm).elim
    | cons k w =>
      have b := ih k (P.node w) hx w rfl
      rw [List.append_assoc,List.singleton_append,add_assoc,← L.increment] at b
      exact b

def Check (direct : Flags → Prop) : Prop :=
  ∀ w : Flags, w ≠ [] → w.length ≤ 71 →
    L.Covered direct (P.node w) [] (7 - left w)

theorem partition {direct : Flags → Prop} (c : L.Check direct) (w : Flags)
    (hne : w ≠ []) (le : w.length ≤ 71) :
    direct w ∨ ∃ s, G.Accept G.start w s ∧ Paid w s := by
  have b := L.open_family (c w hne le) w rfl
  rw [List.nil_append] at b
  rcases b with d|⟨s,path,h⟩
  · exact Or.inl d
  · exact Or.inr ⟨s,path,by unfold Paid; unfold bill at h; omega⟩

end Layers
end Profiles

def Direct (solve : Solver) (w : Flags) : Prop :=
  ∀ (l : ℕ) (ns : List ℕ) (r : ℕ), ns.map flag = w →
    ∀ f : Fold (spell l ns r), 2 * f.score ≤ 3 * (solve (spell l ns r)).score

variable {ι α β : Type} {G : Graph ι} {solve : Solver}

theorem short_of_partition {P : Profiles G α} (L : P.Layers)
    (c : L.Check (Direct solve)) (lower : Dominates solve G) : ShortCases solve := by
  intro l n ns r le f
  have p := L.partition c ((n::ns).map flag) (by simp) (by rw [List.length_map]; exact le)
  rcases p with d|⟨s,path,pay⟩
  · exact d l (n::ns) r rfl f
  · have upper := f.conflict_gaps
    have bound := lower l n ns r s path
    unfold Paid at pay
    omega

theorem via_profiles (time : Timed solve) (lower : Dominates solve G)
    {A : Profiles G α} (a : A.Universal)
    {B : Profiles G β} (L : B.Layers) (b : L.Check (Direct solve)) : TwoThirds :=
  sufficient time (A.hasRate a lower) (short_of_partition L b lower)

end Ratio
