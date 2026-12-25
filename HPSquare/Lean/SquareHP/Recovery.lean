module

public import SquareHP.Sync

/-! Synchronization for actual low-loss folds. The remaining hypotheses
    on the five-row schedule are pointwise checks on the input spacers. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
variable {s : Size} (B : s.Program)

/-- Local requirements on the five rows of a list. -/
structure ListRules (l : ℕ) : Prop where
  outerLo : s.BoundaryRule l true (B.intra l)
  innerLo : s.InnerRule l (B.intra (l+1))
  center : s.BoundaryRule l false (B.intra (l+2))
  innerHi : s.InnerRule l (B.intra (l+3))
  outerHi : s.BoundaryRule l true (B.intra (l+4))

variable (f : Fold B.schedule.tape.word) (low : 672*(s.ceiling-f.score) < s.mobile)
  {l : ℕ} (h : Block l) {j : ℕ}

def Cheap (r : Fin 5) (j : ℕ) :=
  4*(B.grid f low h).charge ((B.grid f low h).marks r s.baseLink (s.pitch l) j) < s.pitch l

noncomputable def codeIndex (r : Fin 5) (j u : ℕ) :=
  (B.grid f low h r).holder (codePos s.baseLink (s.pitch l) j u)

theorem sync_three (hj : j ≤ s.countF l) (o i c : Fin 5)
    (ord : (o.val+1 = i.val ∧ i.val+1 = c.val) ∨ (c.val+1 = i.val ∧ i.val+1 = o.val))
    (ro : s.BoundaryRule l true (B.intra (l+o.val)))
    (ri : s.InnerRule l (B.intra (l+i.val)))
    (rc : s.BoundaryRule l false (B.intra (l+c.val)))
    (cheap : B.Cheap f low h i j) (u : ℕ) (p : u ≤ 3) :
    B.codeIndex f low h o j u = B.codeIndex f low h i j u ∧
    B.codeIndex f low h c j u = B.codeIndex f low h i j u := by
  let G := B.grid f low h
  have frame := B.code_framed f low h i
  let W := G.four i frame hj cheap
  have need (v : ℕ) (q : v ≤ 3) :
      4*s.V j v < 4 + ((G o).mass (B.intra (l+o.val)) (W.idx v) : ℤ) +
        (G c).mass (B.intra (l+c.val)) (W.idx v) := by
    change 4*s.V j v < 4 + (B.intervalLength f low h o (B.codeIndex f low h i j v) : ℤ) +
      B.intervalLength f low h c (B.codeIndex f low h i j v)
    have load := ri j hj v q
    have side := (s.V_bounds hj v).2.2
    have here : (B.grid f low h i).Holds (B.codeIndex f low h i j v)
        (codePos s.baseLink (s.pitch l) j v) := frame j hj v q
    rcases ord with ⟨a,b⟩|⟨a,b⟩
    · exact B.interval_test f low h a b here side load
    · have z := B.interval_test f low h a b here side load
      omega
  obtain ⟨x,y⟩ := W.sync hj ro rc need u p
  exact ⟨B.grid_unique f low h o (B.code_framed f low h o j hj u p) x,
    B.grid_unique f low h c (B.code_framed f low h c j hj u p) y⟩

def Synced (j : ℕ) :=
  ∀ u, u ≤ 3 → ∀ r : Fin 5, (B.grid f low h r).Holds
    (B.codeIndex f low h 2 j u) (codePos s.baseLink (s.pitch l) j u)

theorem recover (rules : B.ListRules l) (hj : j ≤ s.countF l)
    (one : B.Cheap f low h 1 j) (three : B.Cheap f low h 3 j) :
    B.Synced f low h j := by
  intro u p r
  have a := B.sync_three f low h hj 0 1 2 (by decide) rules.outerLo rules.innerLo
    rules.center one u p
  have b := B.sync_three f low h hj 4 3 2 (by decide) rules.outerHi rules.innerHi
    rules.center three u p
  have eq : B.codeIndex f low h r j u = B.codeIndex f low h 2 j u := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by
      have := (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide)
      exact this r) with rfl|rfl|rfl|rfl|rfl
    · exact a.1.trans a.2.symm
    · exact a.2.symm
    · rfl
    · exact b.2.symm
    · exact b.1.trans b.2.symm
  rw [← eq]
  exact B.code_framed f low h r j hj u p

theorem recover_rail (rules : B.ListRules l) (rail : l ≠ 10) (hj : j ≤ 4) :
    B.Synced f low h j :=
  B.recover f low h rules (by rwa [countF,ite_eq_right rail])
    (B.rail_cheap f low h rail 1 j hj) (B.rail_cheap f low h rail 3 j hj)

end SquareHP.Rails.Size.Program
