module
public import HPStatement

/-! Comparator prompt only. The two required holes live in this target
alone. No solution module imports this file. -/
public section
set_option warningAsError false

theorem HPClaim.apx : HPClaim.hardness := by sorry
theorem HPClaim.gap : HPClaim.fixedGap := by sorry
