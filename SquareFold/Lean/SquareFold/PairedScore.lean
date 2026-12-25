module

public import SquareFold.PairedSupply

/-! Connect the paired rejection to the comparison at the requested
integer target. The scan covers either ordering of the two populations. -/
@[expose] public section
namespace SquareFold.Middle

variable {m N L W b a q I G : ℤ}

inductive ScanRule where
  | charge | mass | sparse

def needFor : ScanRule → ℤ → ℤ → Prop
  | .charge, q, y => 7 ≤ q ∧ q+2 ≤ y
  | .mass, q, y => q+2 ≤ y
  | .sparse, _, _ => True

def testFor : ScanRule → ChargeTest → Filters.Test
  | .charge, reject => chargeTest reject
  | .mass, reject => Mass.band reject 0 64
  | .sparse, reject => Sparse.band reject 0 64

theorem scan_row {restricted : ScanRule} {reject : ChargeTest}
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (pass : testFor restricted reject m N L (2*W-1) b a = true) :
    let T := 2*W-1
    let J := j m N L T b a
    let M := runCeiling m W (N-a) (L-b)
    let H := firstCapX W (N-a) (L-b)
    let top := q-priorityI m M J q
    W ≤ m ∧ b < a ∧ (0 ≤ q →
      unequalRow m N L T b a J q = true ∨
      ((needFor restricted q (L-b) ∧ H ≤ M) ∧
       (allBetween 0 top fun r =>
         pairedFlags N L T b a q (priorityR m M J q) r ||
         allBetween (max 0 ((v L T b a+3)/4-q)) top fun l =>
           reject q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l)) = true)) := by
  cases restricted
  · simp only [testFor,chargeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      show (2*W-1+1)/2 = W by omega] at pass
    rcases pass with no|⟨⟨size,lt⟩,ok⟩
    · omega
    refine ⟨size,lt,fun pos => ?_⟩
    have row := between ok (by omega) cap
    simpa only [chargeRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      show (2*W-1+1)/2 = W by omega,needFor,and_assoc] using row
  · simp only [testFor,Mass.band,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,show (2*W-1+1)/2 = W by omega] at pass
    rcases pass with no|⟨⟨size,lt,top⟩,ok⟩
    · omega
    refine ⟨size,lt,fun pos => ?_⟩
    have row := between ok (by omega : _ ≤ q) (by omega)
    simpa only [Mass.chargeRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      show (2*W-1+1)/2 = W by omega,needFor] using row
  · simp only [testFor,Sparse.band,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,show (2*W-1+1)/2 = W by omega] at pass
    rcases pass with no|⟨⟨size,lt,top⟩,ok⟩
    · omega
    refine ⟨size,lt,fun pos => ?_⟩
    have row := between ok (by omega : _ ≤ q) (by omega)
    simpa only [Sparse.chargeRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      show (2*W-1+1)/2 = W by omega,needFor,true_and] using row

theorem scan_excludes {restricted : ScanRule} {reject : ChargeTest}
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (pay : W ≤ m → demand m (runCeiling m W (N-a) (L-b)) (j m N L (2*W-1) b a) q I G)
    (occupied : b < a → v L (2*W-1) b a ≤ 4*(2*q-I))
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (extra : W ≤ m → 7 ≤ q → q+2 ≤ L-b →
      let J := j m N L (2*W-1) b a
      let M := runCeiling m W (N-a) (L-b)
      let H := firstCapX W (N-a) (L-b)
      let u := reserveY q (L-b) J L H M
      ∀ z : ℤ, z ≤ I → let E := N-2*q+z
                       H ≤ M → H ≤ E → 0 ≤ u →
                        q^2+q+6*(E+u+min u (E-H)) ≤ 3*(4*q+2*m-J)+6*z)
    (supply : SupplyIf (needFor restricted) reject m N L W b a q I G)
    (pass : testFor restricted reject m N L (2*W-1) b a = true) : False := by
  obtain ⟨size,lt,ok⟩ := scan_row lim bound cap pass
  have g := h size
  have := g.low
  have := g.high
  have u := occupied lt
  have row := ok (by omega)
  rcases row with row|⟨⟨big,order⟩,all⟩
  case inr =>
    obtain ⟨l,r,x,y,eq,vlim,flags,reject⟩ := supply size lt big order
    have base := g.necessary
    have right := between all y (by omega)
    rw [Bool.or_eq_true] at right
    rcases right with bad|right
    · exact Bool.noConfusion ((flags _ g.available).symm.trans bad)
    have bad := between right (by omega : _ ≤ l) (by omega)
    exact Bool.noConfusion (reject.symm.trans bad)
  simp only [unequalRow,Bool.or_eq_true,decide_eq_true_eq,show (2*W-1+1)/2=W by omega] at row
  rcases row with row|⟨big,dense,order,ge,pos,lt⟩
  case inr => exact lt.not_ge (extra size big dense _ g.necessary order ge pos)
  simp only [demandRow,Bool.or_eq_true,decide_eq_true_eq,show (2*W-1+1)/2=W by omega] at row
  have lo := g.necessary
  rcases row with old|bad|⟨big,many,bound,small⟩
  · exact priorityRow_excludes g f lt old
  · omega
  have := pay size (by omega) (by omega)
  have := g.linear big
  omega

theorem charge_excludes {reject : ChargeTest}
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (pay : W ≤ m → demand m (runCeiling m W (N-a) (L-b)) (j m N L (2*W-1) b a) q I G)
    (occupied : b < a → v L (2*W-1) b a ≤ 4*(2*q-I))
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (extra : W ≤ m → 7 ≤ q → q+2 ≤ L-b →
      let J := j m N L (2*W-1) b a
      let M := runCeiling m W (N-a) (L-b)
      let H := firstCapX W (N-a) (L-b)
      let u := reserveY q (L-b) J L H M
      ∀ z : ℤ, z ≤ I → let E := N-2*q+z
                       H ≤ M → H ≤ E → 0 ≤ u →
                        q^2+q+6*(E+u+min u (E-H)) ≤ 3*(4*q+2*m-J)+6*z)
    (supply : ChargeSupply reject m N L W b a q I G)
    (pass : chargeTest reject m N L (2*W-1) b a = true) : False :=
  scan_excludes (restricted := .charge) h pay occupied f lim bound cap extra
    supply pass

theorem paired_excludes
    (h : W ≤ m → Deep m (runCeiling m W (N-a) (L-b)+1) (j m N L (2*W-1) b a) q I G)
    (pay : W ≤ m → demand m (runCeiling m W (N-a) (L-b)) (j m N L (2*W-1) b a) q I G)
    (occupied : b < a → v L (2*W-1) b a ≤ 4*(2*q-I))
    (f : RunFlags N L (2*W-1) b a q I G)
    (lim : 12*j m N L (2*W-1) b a ≤ 529)
    (bound : v L (2*W-1) b a ≤ 8*q)
    (cap : q ≤ surplusCap (j m N L (2*W-1) b a)/2)
    (extra : W ≤ m → 7 ≤ q → q+2 ≤ L-b →
      let J := j m N L (2*W-1) b a
      let M := runCeiling m W (N-a) (L-b)
      let H := firstCapX W (N-a) (L-b)
      let u := reserveY q (L-b) J L H M
      ∀ z : ℤ, z ≤ I → let E := N-2*q+z
                       H ≤ M → H ≤ E → 0 ≤ u →
                        q^2+q+6*(E+u+min u (E-H)) ≤ 3*(4*q+2*m-J)+6*z)
    (supply : PairedSupply m N L W b a q I G)
    (pass : pairedTest m N L (2*W-1) b a = true) : False :=
  charge_excludes h pay occupied f lim bound cap extra supply pass

end SquareFold.Middle

namespace SquareFold.Units
open SquareHP Middle

variable {w : Word} {s t : Finset (Idx w)} {v m W : ℤ}

theorem Comparison.score_if {restricted : ScanRule} {reject : ChargeTest} (sound : SupplyReady (needFor restricted) reject s t v W)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (testFor restricted reject) m s.card t.card (2*W-1) = true) :
    W ≤ v := by
  by_contra! low
  have par := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have m0 := par.1
  let p := h.products d (by omega) (by omega)
  have mat := p.both ord ms mt
  have bad := mat.failure low (by omega)
  let g := p.ledger ord ms mt
  have lim := (extra_bound low (by omega) (p.extra ord ms mt) mat).1
  have ck := Scan.accepted ok g.cover g.order (Int.ofNat_le.mpr (limits s).1)
    (Int.ofNat_le.mpr (limits s).2) lim bad.bound
  have inc : Middle.v t.card (2*W-1) (units t) (units s) ≤ 4*((edges s t).card:ℤ) :=
    bad.possible.right
  have bound := total_most s t
  have cap := (h.budget d (by omega) ms mt pos low pk.peaks).q_cap
  refine scan_excludes ?_ ?_ (occupied_bound c low) (Prior.run_flags sides d low a) lim (by omega) cap ?_
    (both.supply_if sound d sides (by omega) ms mt low c a) ck
  · intro size
    apply h.depth_at d (by omega) ms mt _ low _
    · exact pk.cap low (size.trans ms) (size.trans mt)
    · unfold runCeiling
      omega
    unfold runCeiling
    omega
  · intro size
    apply h.demand d (by omega) ms mt _ low
    · exact pk.cap low (size.trans ms) (size.trans mt)
    unfold runCeiling
    omega
  exact fun size big dense => both.unequal d (by omega) ms mt low size big dense

theorem Comparison.ready_score {reject : ChargeTest} (sound : ChargeReady reject s t v W)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (chargeTest reject) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .charge) (reject := reject)
    (fun _ _ big => Or.inl ⟨big.1,big.2,sound⟩) d sides ord ms mt pos pk both c a ok

theorem Comparison.mass_score (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Mass.band (massReject W) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .mass) (reject := massReject W)
    (fun _ _ dense => Or.inr (Or.inl ⟨rfl,dense,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.refined_score {reject : ChargeTest} (r : Refines W reject)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band reject 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := reject)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inl r,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.swing_score {reject : ChargeTest} (r : WithSwing W reject)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band reject 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := reject)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inl r,swing⟩,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.slot_score (slot : Swing.SlotPrices s t v)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band (slots W) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := slots W)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨rfl,slot⟩)),swing⟩,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.site_score (site : SitePrices s t v)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band (halves W) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := halves W)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inr (Or.inl ⟨rfl,site⟩),swing⟩,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.dual_score (site : SitePrices s t v)
    (window : Swing.CapPrices s t v)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band (dualCuts W) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := dualCuts W)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,site,window⟩))),swing⟩,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.return_score {reject : ChargeTest}
    (kind : reject = returns W ∨ (reject = offsetCuts W ∧ ShiftPrices s t v) ∨
        (reject = linked W ∧ SixPrices s t v ∧ Swing.PairPrices s t v ∧
          Swing.SmallRanksPrices s t v ∧ Swing.TriplePrices s t v) ∨ Extension reject s t v W)
    (site : SitePrices s t v)
    (ranks : Swing.RanksPrices s t v) (free : Swing.FreePrices s t v) (extra : ReturnPrices s t v)
    (swing : Swing.Prices s t v)
    (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band (reject) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.score_if (restricted := .sparse) (reject := reject)
    (fun _ _ _ => Or.inr (Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨kind,site,ranks,free,extra⟩))),swing⟩,mass⟩)) d sides ord ms mt pos pk both c a ok

theorem Comparison.sparse_score (mass : MassReady s t v)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (Sparse.band (sparse W) 0 64) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.refined_score (sparse_refines W) mass d sides ord ms mt pos pk both c a ok

theorem Comparison.curve_score {reject : ChargeTest} (sound : WithCurve reject)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (chargeTest reject) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.ready_score (Or.inl sound) d sides ord ms mt pos pk both c a ok

theorem Comparison.charge_score {reject : ChargeTest} (sound : SoundCharge reject)
    (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked (chargeTest reject) m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.curve_score sound.curve d sides ord ms mt pos pk both c a ok

theorem Comparison.paired_score (h : Comparison s t v) (d : Disjoint s t)
    (sides : Alignment.Sides s t) (ord : units t ≤ units s)
    (ms : m ≤ s.card) (mt : m ≤ t.card) (pos : 0 ≤ v)
    (pk : Priority (preferred s t) s t v)
    (both : CompletePrices s t v) (c : RealIncidence s t v)
    (a : ∀ g : units t < units s, Prior.Paid d g (fun _ => Prior.rule d g) v)
    (ok : Scan.checked pairedTest m s.card t.card (2*W-1) = true) :
    W ≤ v :=
  h.charge_score paired_sound d sides ord ms mt pos pk both c a ok

end SquareFold.Units
