module

public import SquareFold.LastRanges
public import SquareFold.PublicDecode
public import SquareFold.CutFinish
public import SquareFold.Short18W14Part009
public import SquareFold.Interval
public import SquareFold.Projection
public import SquareFold.Five
public import SquareFold.Thirteen
public import SquareFold.BudgetFinish
public import SquareFold.ShortSecond
public import SquareFold.MiddleBridge
public import SquareFold.MiddleSharp
public import SquareFold.FlagBridge
public import SquareFold.Survivors
public import SquareFold.DirectedBridge
public import SquareFold.Remaining
public import SquareFold.ProductBridge
public import SquareFold.BlockTransfer
public import SquareFold.CutBridge
public import SquareFold.MarkedBridge
public import SquareFold.TableBridge
public import SquareFold.ReplayBridge
public import SquareFold.ReplayLabels
public import SquareFold.ReplayBlock
public import SquareFold.Drawing
public import SquareFold.DrawingExample
public import SquareFold.JointBridge
public import SquareFold.DirectedWinner
public import SquareFold.SpacedBridge
public import SquareFold.PriorPaid
public import SquareFold.FlagBudget
public import SquareFold.PriorReading
public import SquareFold.PriorLedger
public import SquareFold.PriorUsage
public import SquareFold.PriorBridge
public import SquareFold.PriorTurns
public import SquareFold.PriorFree
public import SquareFold.Regrouped
public import SquareFold.OverlapBridge
public import SquareFold.Omissions
public import SquareFold.SurplusBridge
public import SquareFold.CertifiedRanges
public import SquareFold.GapRuns
public import SquareFold.RunBridge
public import SquareFold.DeepRanges
public import SquareFold.PriorityPeaks
public import SquareFold.PriorityRanges
public import SquareFold.DemandBridge
public import SquareFold.DemandList
public import SquareFold.FreeSearch
public import SquareFold.UnequalBridge
public import SquareFold.PairedBridge
public import SquareFold.TrimBridge
public import SquareFold.CurveBridge
public import SquareFold.BlockScreen
public import SquareFold.BlockCases
public import SquareFold.BlockWitness
public import SquareFold.ClipSingles
public import SquareFold.BlockBridge
public import SquareFold.SoloBridge
public import SquareFold.MassBridge
public import SquareFold.SparseBridge
public import SquareFold.CountBridge
public import SquareFold.SwingBridge
public import SquareFold.TwinBridge
public import SquareFold.ExactMarkBridge
public import SquareFold.CornerBridge
public import SquareFold.SlotCases
public import SquareFold.SlotBridge
public import SquareFold.SiteCases
public import SquareFold.SiteBridge
public import SquareFold.DualCutBridge
public import SquareFold.ReturnBridge
public import SquareFold.ShiftCases
public import SquareFold.ShiftBridge
public import SquareFold.LinkCases
public import SquareFold.LinkBridge
public import SquareFold.SingleCases
public import SquareFold.SingleBridge
public import SquareFold.ArcCounts
public import SquareFold.ArcPeak
public import SquareFold.ArcColumns
public import SquareFold.ArcAccept
public import SquareFold.ArcSites
public import SquareFold.ArcCases
public import SquareFold.ArcFinish
public import SquareFold.WideArcScan
public import SquareFold.WideArcPhysical
public import SquareFold.WideArcCases
public import SquareFold.ArcThree
public import SquareFold.TriangleScan
public import SquareFold.TriangleCases
public import SquareFold.SparsePieces
public import SquareFold.TightFinish
public import SquareFold.WideArcFinish
public import SquareFold.DozenFinish
public import SquareFold.ClosePrefix
public import SquareFold.CloseSites
public import SquareFold.CloseSingle
public import SquareFold.CloseTable
public import SquareFold.CloseYPair
public import SquareFold.TightTurn3L
public import SquareFold.TightCases
public import SquareFold.SeventyFinish
public import SquareFold.NestedGrant
public import SquareFold.NestedBins
public import SquareFold.NestedGaps
public import SquareFold.SharedBins
public import SquareFold.SharedParts
public import SquareFold.SharedExtension
public import SquareFold.DirectBoundary
public import SquareFold.Shared64L
public import SquareFold.MixedInterior
public import SquareFold.CutSixtyFour
public import SquareFold.FinalTables
public import SquareFold.MixedOpposite
public import SquareFold.FinalInterior
public import SquareFold.CutSixtyOne
public import SquareFold.FinalTheorem
public import SquareFold.MixedCases
public import SquareFold.MixedSweep
public import SquareFold.MixedReplay
public import SquareFold.TightGeometry
public import SquareFold.CloseAlternative
public import SquareFold.TightExtension
public import SquareFold.DozenCases
public import SquareFold.DozenSingle
public import SquareFold.DozenGap15_4
public import SquareFold.DozenGap15_5
public import SquareFold.DozenGap16_4
public import SquareFold.DozenGap16_5
public import SquareFold.SixPrice
public import SquareFold.BinWitness
public import SquareFold.BinMinimum
public import SquareFold.LinkPrice
public import SquareFold.EvenMarked
public import SquareFold.ReturnPrice

@[expose] public section
namespace SquareFold
open SquareHP

/-- General dependency boundary. This implication is proved, and
the geometric, finite and machine hypotheses remain open. -/
theorem from_certificates
    (interval : (w : Word) → Fold w) (middle : (w : Word) → ℕ → Fold w)
    (large : (w : Word) → Fold w) (bound : Circle.Bound)
    (coverage : Circle.FiniteCoverage bound)
    (realizes : Circle.Realizes (Circle.compressed bound) interval)
    (finite : (makePlans interval middle large).Middle)
    (geometry : (makePlans interval middle large).Drawings)
    (time : (makePlans interval middle large).Efficient) : Certified :=
  assemble _ (small_of_interval
    (Circle.interval_of_coverage ((Circle.coverage_iff bound).mpr coverage) realizes)
    middle large) finite geometry time

/-- Specializing to checked rank plans discharges the entire physical
realization hypothesis for the interval part of the proof. -/
theorem from_plans
    (pick : Circle.Picker) (middle : (w : Word) → ℕ → Fold w)
    (large : (w : Word) → Fold w)
    (coverage : Circle.FiniteCoverage (Circle.prediction pick))
    (finite : (makePlans (Circle.interval pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval pick) middle large).Drawings)
    (time : (makePlans (Circle.interval pick) middle large).Efficient) : Certified :=
  from_certificates _ middle large _ coverage (Circle.realizes pick) finite geometry time

/-- Concrete search for the small cases. Only existence of adequate
short certificates is needed from the interval computation. -/
theorem from_witnesses
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Witnesses)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_plans _ middle large (Circle.Search.coverage coverage) finite geometry time

/-- The first three minority sizes have now been discharged. -/
theorem from_four
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Remaining 4)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_witnesses _ _ (Circle.Search.witnesses_of_four coverage) finite geometry time

/-- Only balanced samples remain for the short-range proof. -/
theorem from_seven
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Remaining 7)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_witnesses _ _ (Circle.Search.extend_cases coverage) finite geometry time

/-- Thirteen distinct remaining targets suffice
for the short range, since the search tries smaller samples as well. -/
theorem from_thresholds
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Pending)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  assemble _ (small_of_interval (Circle.Search.short_of_pending coverage)
    middle large) finite geometry time

/-- The short range from twelve has twelve distinct remaining thresholds. -/
theorem from_twelve
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Tail)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_thresholds _ _ (Circle.Search.pending_of_tail coverage) finite geometry time

theorem from_thirteen
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 13)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_twelve _ _ (Circle.Search.tail_of_later coverage) finite geometry time

theorem from_fourteen
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (finite : (makePlans (Circle.interval Circle.Search.pick) middle large).Middle)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_thirteen _ _ (Circle.Search.later_fourteen coverage) finite geometry time

/-- Use the common drawing inequalities at the 122 numerical successes.
The 170 other requests require additional information. -/
theorem from_split
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (general : (makePlans (Circle.interval Circle.Search.pick) middle large).General)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Detailed)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_fourteen _ _ coverage (Plans.middle_of_split general detail) geometry time

/-- The first group needs the general drawing bounds. The next
also needs the flag comparison. The last 136 retain the detailed
obligation including the special cycle cases. -/
theorem from_flags
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (general : (makePlans (Circle.interval Circle.Search.pick) middle large).General)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).Flagged)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Profiles)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_split _ _ coverage general (Plans.detailed_of_flags flags detail) geometry time

/-- Use the exact directed edge counts and the lower bound for each
reading on another thirteen requests. -/
theorem from_directed
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (general : (makePlans (Circle.interval Circle.Search.pick) middle large).General)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).Flagged)
    (direction : (makePlans (Circle.interval Circle.Search.pick) middle large).Directed)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (geometry : (makePlans (Circle.interval Circle.Search.pick) middle large).Drawings)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_flags _ _ coverage general flags (Plans.profiles_of_directed direction detail) geometry time

/-- Common drawing bounds on the selected sites cover the infinite
range and 169 middle requests. All hypotheses refer to the same plans. -/
theorem from_products
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (common : (makePlans (Circle.interval Circle.Search.pick) middle large).Common)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_fourteen _ _ coverage (Plans.middle_of_common common detail)
    (Plans.drawings_of_common common) time

/-- Use both insertion rules in just the preferred reading. Each
comparison now concerns actual cyclic cuts of the selected sites. -/
theorem from_cuts
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (comparisons : (makePlans (Circle.interval Circle.Search.pick) middle large).CutBounds)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_products _ _ coverage (Plans.common_of_cuts comparisons) detail time

/-- The first and second credits and all overlap allowances
are explicit functions of the selected sites. -/
theorem from_prices
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (comparisons : (makePlans (Circle.interval Circle.Search.pick) middle large).PriceBounds)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_cuts _ _ coverage (Plans.cuts_of_prices comparisons) detail time

/-- The shared drawing obligations now use the ten-label ordinary,
opening and terminal rules and only the two actual end cap charges. -/
theorem from_tables
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (inserts : (makePlans (Circle.interval Circle.Search.pick) middle large).InsertionRules)
    (centers : (makePlans (Circle.interval Circle.Search.pick) middle large).CenterRule)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).FlagRule)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_prices _ _ coverage (Plans.prices_of_tables inserts centers flags) detail time

/-- Both finite insertion inductions are checked. The remaining
insertion obligation concerns the lists and physical realization. -/
theorem from_schedules
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (schedules : (makePlans (Circle.interval Circle.Search.pick) middle large).Scheduled)
    (centers : (makePlans (Circle.interval Circle.Search.pick) middle large).CenterRule)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).FlagRule)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) : Certified :=
  from_tables _ _ coverage (Plans.insertion_of_scheduled schedules) centers flags detail time

/-- Assemble using a joint insertion candidate and a further proposal.
The directed estimate is only required when the explicit residual test
fails. The same combined plans must satisfy the machine bound. -/
theorem from_joint (base other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14)
    (centers : (combinedPlans (Circle.interval Circle.Search.pick) base other).Difficult)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base other).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base other).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base other).Efficient) :
    Certified :=
  from_tables (combine base other) (fun w => combine base other w (cap w)) coverage
    (Plans.combined_insertions seed) (Plans.combined_centers seed centers) flags detail time

/-- The unequal center cases only require a bound for the explicit
bills on the two physical token rows at one of the two priorities. -/
theorem from_rows (base other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14)
    (rows : (combinedPlans (Circle.interval Circle.Search.pick) base other).Alignments)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base other).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base other).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base other).Efficient) :
    Certified :=
  from_joint base other seed coverage (Plans.difficult_of_alignments rows) flags detail time

/-- The directed alignment obligation is reduced to cyclic order and
a separate score comparison on each of two computed nested lists. -/
theorem from_arcs (base other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14)
    (arcs : (combinedPlans (Circle.interval Circle.Search.pick) base other).ArcBounds)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base other).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base other).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base other).Efficient) :
    Certified :=
  from_rows base other seed coverage (Plans.alignments_of_parts arcs) flags detail time

/-- With the physical order and end corrections in place the directed
part needs the local entry table and a score comparison for each
substantial trimmed drawing. -/
theorem from_drawings (base other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14)
    (drawings : (combinedPlans (Circle.interval Circle.Search.pick) base other).DirectedDrawings)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base other).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base other).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base other).Efficient) :
    Certified :=
  from_arcs base other seed coverage (Plans.arcs_of_drawings drawings) flags detail time

/-- The directed part now asks only for score coverage on the
two explicit trimmed lists, at one fixed priority for each request. -/
theorem from_scores (base other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14)
    (scores : (combinedPlans (Circle.interval Circle.Search.pick) base other).DirectedScores)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base other).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base other).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base other).Efficient) :
    Certified :=
  from_drawings base other seed coverage (Plans.drawings_of_scores scores) flags detail time

/-- It suffices to cover one directed bill with a candidate using
actual selected contacts. Compare this candidate with the seeded
fold and all remaining proposals by their actual scores. -/
theorem from_winner (base draw other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14) (pay : PaysWinner draw)
    (flags : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).FlagRule)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).Efficient) :
    Certified :=
  from_scores base (combine draw other) seed coverage (Plans.scores_of_winner pay) flags detail time

/-- The two score rules cover the large range and 133 middle
entries. The remaining middle obligations are disjoint. -/
theorem from_basic (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).Basic)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).FlagCases)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_fourteen middle large coverage (a.middle flags detail) a.drawings time

/-- Using actual center incidence leaves 33 flag requests. -/
theorem from_centered (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).Centered)
    (flags : (makePlans (Circle.interval Circle.Search.pick) middle large).Rest)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_fourteen middle large coverage (a.finish flags detail) a.drawings time

/-- Discharge the flag arithmetic via the actual gains and incidence
counts, leaving the price inequalities for the specified shifts. -/
theorem from_prior (base draw other : Candidate) (seed : Seeded base)
    (coverage : Circle.Search.Later 14) (pay : PaysWinner draw)
    (prior : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).PriorPayments)
    (detail : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).Finer)
    (time : (combinedPlans (Circle.interval Circle.Search.pick) base (combine draw other)).Efficient) :
    Certified :=
  from_fourteen _ _ coverage
    ((Plans.centered_of_winner seed pay _ other).finish (Plans.rest_of_prior seed prior) detail)
    (Plans.centered_of_winner seed pay _ other).drawings time

/-- A plan satisfying the proved regrouped geometric conditions
needs only the finer middle requests, short coverage and machine. -/
theorem from_regrouped (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).Regrouped)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Finer)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_fourteen middle large coverage (a.finish detail) a.toCentered.toBasic.drawings time

/-- With the isolated-site correction, 120 middle requests remain. -/
theorem from_corrected (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).Corrected)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).ProfilesLeft)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_fourteen middle large coverage (a.finish detail) a.toRegrouped.toCentered.toBasic.drawings time

/-- The flag budget and the exact overlap identity leave 101 requests. -/
theorem from_budgeted (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).Budgeted)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).Pending)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_fourteen middle large coverage (a.finish detail)
    a.toCorrected.toRegrouped.toCentered.toBasic.drawings time

/-- Run caps and the corresponding incidence budget leave 81 requests. -/
theorem from_runs (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithRuns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterRuns)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_budgeted middle large coverage a.toBudgeted (by
    intro i _ w fit g
    exact a.finish detail i w fit g) time

/-- Concentrating the isolated runs leaves 75 middle requests. -/
theorem from_depth (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithRuns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterDepth)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_budgeted middle large coverage a.toBudgeted (by
    intro i _ w fit g
    exact a.deep_finish detail i w fit g) time

/-- Giving doubles priority leaves 56 middle requests. -/
theorem from_priority (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithPriority)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterPriority)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_depth middle large coverage a.toWithRuns (by
    intro i _ w fit g
    exact a.priority_finish detail i w fit g) time

/-- Occupied centers and the marked bin charge leave 51 requests. -/
theorem from_demand (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithPriority)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterDemand)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_priority middle large coverage a (by
    intro i _ w fit g
    exact a.demand_finish detail i w fit g) time

/-- Separate isolation counts in the larger reading leave 49 requests. -/
theorem from_unequal (middle : Candidate) (large : (w : SquareHP.Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBoth)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterUnequal)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_demand middle large coverage a.toWithPriority (by
    intro i _ w fit g
    exact a.unequal_finish detail i w fit g) time

/-- Joint long-mark charges leave 35 middle requests. -/
theorem from_paired (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBoth)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterPaired)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_unequal middle large coverage a (by
    intro i _ w fit g
    exact a.paired_finish detail i w fit g) time

/-- Capping the larger population leaves 34 middle requests. -/
theorem from_trim (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBoth)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterTrim)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_paired middle large coverage a (by
    intro i _ w fit g
    exact a.trim_finish detail i w fit g) time

/-- Retaining the square leaves 33 middle requests. -/
theorem from_curve (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBoth)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterCurve)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_trim middle large coverage a (by
    intro i _ w fit g
    exact a.curve_finish detail i w fit g) time

/-- Splitting at the largest Y bin leaves 29 middle requests. -/
theorem from_blocks (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBlocks)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterBlocks)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_curve middle large coverage a.toWithBoth (by
    intro i _ w fit g
    exact a.blocks_finish detail i w fit g) time

/-- Charging marks outside doubles leaves 28 middle requests. -/
theorem from_solo (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithBlocks)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSolo)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_blocks middle large coverage a (by
    intro i _ w fit g
    exact a.solo_finish detail i w fit g) time

/-- Weighted blocks and bin separation leave 26 middle requests. -/
theorem from_mass (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithMass)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterMass)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_solo middle large coverage a.toWithBlocks (by
    intro i _ w fit g
    exact a.mass_finish detail i w fit g) time

/-- The peeled-area comparison leaves 22 middle requests. -/
theorem from_sparse (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithMass)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSparse)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_mass middle large coverage a (by
    intro i _ w fit g
    exact a.sparse_finish detail i w fit g) time

/-- Exact concentration after peeling leaves 20 middle requests. -/
theorem from_counts (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithMass)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterCount)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_sparse middle large coverage a (by
    intro i _ w fit g
    exact a.counted_finish detail i w fit g) time

/-- Charging singleton pairs and matching two runs leaves 19 middle requests. -/
theorem from_swing (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSwing)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSwing)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_counts middle large coverage a.toWithMass (by
    intro i _ w fit g
    exact a.swing_finish detail i w fit g) time

/-- Counting the opposite marks of full doubles leaves 18 middle requests. -/
theorem from_twins (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSwing)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterTwin)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_swing middle large coverage a (by
    intro i _ w fit g
    exact a.twin_finish detail i w fit g) time

/-- The exact loss in the marked product leaves 17 middle requests. -/
theorem from_exact_marks (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSwing)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterExactMark)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_twins middle large coverage a (by
    intro i _ w fit g
    exact a.exact_mark_finish detail i w fit g) time

/-- The two bilinear lower bounds leave 14 middle requests. -/
theorem from_corners (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSwing)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterCorner)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_exact_marks middle large coverage a (by
    intro i _ w fit g
    exact a.corner_finish detail i w fit g) time

/-- The four intervals at target 41 leave 13 middle requests. -/
theorem from_slots (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSlots)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSlot)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_corners middle large coverage a.toWithSwing (by
    intro i _ w fit g
    exact a.slot_finish detail i w fit g) time

/-- The site bisection at target 28 leaves 12 middle requests. -/
theorem from_sites (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSites)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSite)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_slots middle large coverage a.toWithSlots (by
    intro i _ w fit g
    exact a.site_finish detail i w fit g) time

/-- With both product bounds and the two cuts, eleven middle requests remain. -/
theorem from_dual_cuts (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithDualCuts)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterDualCut)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_sites middle large coverage a.toWithSites (by
    intro i _ w fit g
    exact a.dual_cut_finish detail i w fit g) time

/-- Adding the return price removes request 93. -/
theorem from_returns (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithReturns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterReturn)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_dual_cuts middle large coverage a.toWithDualCuts (by
    intro i _ w fit g
    exact a.return_finish detail i w fit g) time

/-- The skipped head removes request 96. -/
theorem from_shift (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithReturns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterShift)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_returns middle large coverage a (by
    intro i _ w fit g
    exact a.shift_finish detail i w fit g) time

/-- The two-reading test removes request 73. -/
theorem from_link (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithLinks)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterLink)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_shift middle large coverage a.toWithReturns (by
    intro i _ w fit g
    exact a.link_finish detail i w fit g) time

/-- The singleton test removes request 62. -/
theorem from_single (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithSingles)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSingle)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_link middle large coverage a.toWithLinks (by
    intro i _ w fit g
    exact a.single_finish detail i w fit g) time

/-- The two-block test removes request 76. -/
theorem from_arc (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithArcs)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterArc)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_single middle large coverage a.toWithSingles (by
    intro i _ w fit g
    exact a.arc_finish detail i w fit g) time

/-- The sixteen-match comparison removes request 87. -/
theorem from_wide_arc (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithWideArcs)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterWideArc)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_arc middle large coverage a.toWithArcs (by
    intro i _ w fit g
    exact a.wide_arc_finish detail i w fit g) time

/-- The protected-boundary comparison removes request 67. -/
theorem from_dozen (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithDozens)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterDozen)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_wide_arc middle large coverage a.toWithWideArcs (by
    intro i _ w fit g
    exact a.dozen_finish detail i w fit g) time

/-- Both orientations of the close-turn comparison remove request 70. -/
theorem from_seventy (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithTightTurns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterSeventy)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_dozen middle large coverage a.toWithDozens (by
    intro i _ w fit g
    exact a.seventy_finish detail i w fit g) time

/-- The triangle and close-turn comparisons leave only the
middle requests at 61 and 64. -/
theorem from_tight (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithTightTurns)
    (detail : (makePlans (Circle.interval Circle.Search.pick) middle large).AfterTight)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_seventy middle large coverage a (by
    intro i _ w fit g
    exact a.tight_finish detail i w fit g) time

/-- The final numerical comparisons suffice for the entire middle
range. Short coverage and the machine are separate obligations. -/
theorem from_last (middle : Candidate) (large : (w : Word) → Fold w)
    (coverage : Circle.Search.Later 14)
    (a : (makePlans (Circle.interval Circle.Search.pick) middle large).WithMixed)
    (first : Middle.Last61) (second : Middle.Last64)
    (time : (makePlans (Circle.interval Circle.Search.pick) middle large).Efficient) :
    Certified :=
  from_tight middle large coverage a.toWithTightTurns (fun _ _ _ fit _ =>
    a.all_paid first second fit) time

end SquareFold
