module
public import HPStatement
public import TriAPX.Hardness

/-! This side of the comparison proves the external statements.
No challenge holes are imported. -/
public section
namespace HPClaim
open TriAPX TriAPX.Binary
namespace Bridge

theorem adjacent (a b : Point) : edge a b ↔ Adj a b := by
  simp only [edge, Adj, dirs, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.fst_sub, Prod.snd_sub]
  omega

variable {w : Word}

def index (w : Word) : Fin (bits w).length ≃ Idx w := finCongr (Binary.length w)

theorem letter (i : Fin (bits w).length) : (bits w).get i = 1 ↔ index w i ∈ hs w := by
  rw [mem_hs]
  rw [List.get_eq_getElem, List.get_eq_getElem]
  unfold bits
  rw [List.getElem_map]
  change (if w.get (index w i) = Letter.H then 1 else 0 : Fin 2) = 1 ↔
    w.get (index w i) = Letter.H
  split <;> simp_all

def read (f : Fold w) : Placement (bits w) := f.pos ∘ index w

theorem walk (f : Fold w) : legal (w := bits w) (read f) :=
  ⟨f.avoid.comp (index w).injective,fun _ _ h => (adjacent _ _).mpr (f.step _ _ h)⟩

def realize (w : Word) (p : Placement (bits w)) (a : legal (w := bits w) p) : Fold w where
  pos := p ∘ (index w).symm
  avoid := a.1.comp (index w).symm.injective
  step _ _ e := (adjacent _ _).mp (a.2 _ _ e)

theorem recover (p : Placement (bits w)) (a : legal (w := bits w) p) :
    read (realize w p a) = p := by
  funext i
  simp [read, realize]

theorem count (f : Fold w) : contacts (bits w) (read f) = f.score := by
  apply Finset.card_equiv (Equiv.prodCongr (index w) (index w))
  rintro ⟨i,j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply, Prod.map,
    Fold.mem_contacts, letter, mem_hs, adjacent]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ i.val + 1 < j.val)
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,d,a⟩,fun ⟨a,b,c,d⟩ => ⟨d,a,b,c⟩⟩

theorem isolated (h : Isolated w) : separated (bits w) := by
  intro i a
  obtain ⟨l,r⟩ := h.capped _ ((letter i).mp a)
  refine ⟨l,?_,fun j e b => h.sep _ ((letter i).mp a) _ ((letter j).mp b) e⟩
  exact lt_of_lt_of_eq r (Binary.length w).symm

theorem mass (w : Word) : hydrophobics (bits w) = (hs w).card := by
  apply Finset.card_equiv (index w)
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, letter]

theorem runs (w : Word) : blocks (bits w) = (starts w).card := by
  apply Finset.card_equiv (index w)
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, letter, starts]
  apply and_congr_right
  intro _
  constructor
  · intro h j b e
    obtain ⟨k,rfl⟩ := (index w).surjective j
    exact h k e ((letter k).mpr b)
  · intro h j e b
    exact h _ ((letter j).mp b) e

def tripleCode (x y : ℤ) : Bits :=
  [if x ≠ 0 ∧ y ≠ 0 then 1 else 0, if x = 0 then 1 else 0,
   if x < 0 ∨ y < 0 then 1 else 0]

theorem coded (d : Site) (h : d ∈ dirs) : tripleCode d.1 d.2 = triple d := by
  simp [dirs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem code (f : Fold w) : directions (bits w) (read f) = encode f := by
  unfold directions encode pack moves
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [Binary.length]
  · intro i a b
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi : i < w.length - 1 := by simpa using b
    exact coded (delta f ⟨i,hi⟩) (f.step _ _ rfl)

def task (P : Problem) : CubicHP.Machine.Task :=
  ⟨P.domain, P.feasible, P.objective, P.maximize⟩

theorem source (P : Problem) (h : P.inAPX) : Nonempty (task P).Approximation := by
  obtain ⟨⟨b,s⟩,t,v,c,a,pc,tm,q⟩ := h
  refine ⟨⟨⟨b,s,t,v⟩,c,pc,a,tm,fun x => ⟨(q x).1,fun y fy => ?_⟩⟩⟩
  simp only [one_mul]
  exact (q x).2 y fy

end Bridge

open Bridge

theorem apx : hardness := by
  intro P h
  obtain ⟨a⟩ := source P h
  obtain ⟨F,_,e,c⟩ := Binary.unrestricted (task P) a
  refine ⟨F.ratio,F.target,F.solution,e.ratio,e.inverse,e.target,e.solution,fun r =>
    ⟨e.target_time r,e.solution_time r,fun x => ?_⟩⟩
  obtain ⟨iso,_,feas,near⟩ := c r x
  let w := word (F.target r x)
  change separated (F.target r x) ∧ _
  rw [← bits_word (F.target r x)]
  refine ⟨isolated iso,feas,?_⟩
  intro p hp best
  let f := realize w p hp
  have a₁ : read f = p := recover p hp
  obtain ⟨u,opt⟩ := optimum_attained w
  have b := best (read u) (walk u)
  rw [count,← a₁,count,opt] at b
  rw [← a₁,Bridge.code]
  exact (near f b).2

theorem gap : fixedGap := by
  obtain ⟨k,pk,red⟩ := TriAPX.hardness.2
  refine ⟨k,pk,?_⟩
  intro X enc L h
  obtain ⟨g,t,r⟩ := red enc L h
  obtain ⟨m⟩ := t
  refine ⟨fun x => bits (g x),⟨⟨m.toTM0ComputableAux,m.time,m.outputsFun⟩⟩,fun x => ?_⟩
  obtain ⟨iso,pos,eq,yes,no⟩ := r x
  refine ⟨isolated iso,ceiling (g x),pos,?_,?_,?_,?_⟩
  · rw [mass,runs]
    exact eq
  · intro p hp
    rw [← recover p hp,count]
    exact Fold.score_le_ceiling _ iso
  · intro hx
    obtain ⟨f,e⟩ := optimum_attained (g x)
    exact ⟨read f,walk f,(count f).trans (e.trans (yes hx))⟩
  · intro hx p hp
    rw [← recover p hp,count]
    exact (Nat.mul_le_mul_left k (Fold.le_optimum _)).trans (no hx)

end HPClaim
