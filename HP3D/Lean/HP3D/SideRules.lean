module

public import HP3D.SideAlphabet

/-! Candidate rules from tools/make_side.py. All claims are checked in Lean. -/
@[expose] public section
namespace HP3D.Profile.Scene.Side.Table

def rules : List Rule := [
  ⟨.laterD, .main, true, .any, 6⟩, -- 100, 106
  ⟨.laterD, .main, true, .any, 3⟩, -- 100, 107
  ⟨.laterD, .main, true, .before, 6⟩, -- 100, 108
  ⟨.laterD, .main, true, .before, 3⟩, -- 100, 109
  ⟨.laterD, .main, false, .any, 3⟩, -- 100, 110
  ⟨.laterD, .main, false, .before, 3⟩, -- 100, 111
  ⟨.firstD, .main, true, .any, 6⟩, -- 101, 112
  ⟨.firstD, .main, true, .any, 3⟩, -- 101, 113
  ⟨.firstD, .main, true, .center, 3⟩, -- 101, 114
  ⟨.firstD, .main, true, .before, 6⟩, -- 101, 115
  ⟨.firstD, .main, true, .before, 3⟩, -- 101, 116
  ⟨.firstD, .main, true, .after, 6⟩, -- 101, 117
  ⟨.firstD, .main, true, .after, 3⟩, -- 101, 118
  ⟨.laterA, .main, true, .any, 6⟩, -- 102, 119
  ⟨.laterA, .main, true, .center, 6⟩, -- 102, 120
  ⟨.laterA, .main, true, .before, 6⟩, -- 102, 121
  ⟨.laterA, .main, true, .after, 6⟩, -- 102, 122
  ⟨.laterA, .main, false, .any, 6⟩, -- 102, 123
  ⟨.laterA, .main, false, .center, 6⟩, -- 102, 124
  ⟨.laterA, .main, false, .before, 6⟩, -- 102, 125
  ⟨.laterA, .main, false, .after, 6⟩, -- 102, 126
  ⟨.firstA, .main, true, .any, 6⟩, -- 103, 127
  ⟨.firstA, .main, true, .center, 6⟩, -- 103, 128
  ⟨.firstA, .main, true, .before, 6⟩, -- 103, 129
  ⟨.firstA, .main, true, .after, 6⟩, -- 103, 130
  ⟨.laterW, .main, true, .any, 2⟩, -- 104, 131
  ⟨.laterW, .main, true, .before, 2⟩, -- 104, 132
  ⟨.laterW, .main, true, .after, 2⟩, -- 104, 133
  ⟨.laterW, .main, false, .any, 2⟩, -- 104, 134
  ⟨.laterW, .main, false, .center, 2⟩, -- 104, 135
  ⟨.laterW, .main, false, .before, 2⟩, -- 104, 136
  ⟨.laterW, .main, false, .after, 2⟩, -- 104, 137
  ⟨.firstW, .main, true, .any, 2⟩, -- 105, 138
  ⟨.firstW, .main, true, .center, 2⟩, -- 105, 139
  ⟨.firstW, .main, true, .before, 2⟩, -- 105, 140
  ⟨.firstW, .main, true, .after, 2⟩, -- 105, 141
  ⟨.firstW, .main, true, .emptyBefore, 2⟩, -- 105, 142
  ⟨.firstD, .owner, true, .emptyAfter, 3⟩, -- 101, 143
  ⟨.firstD, .freeOwner, true, .emptyAfter, 3⟩, -- 101, 144
  ⟨.firstD, .first, true, .runEnd, 3⟩, -- 101, 5
  ⟨.firstD, .endOther, true, .any, 6⟩, -- 101, 149
  ⟨.firstD, .endAfter, true, .emptyBefore, 6⟩, -- 101, 148
  ⟨.laterA, .owner, false, .emptyAfter, 6⟩, -- 102, 143
  ⟨.laterA, .freeOwner, true, .emptyAfter, 6⟩, -- 102, 144
  ⟨.laterA, .first, false, .runEnd, 6⟩, -- 102, 5
  ⟨.firstA, .owner, true, .emptyAfter, 6⟩, -- 103, 143
  ⟨.firstA, .freeOwner, true, .emptyAfter, 6⟩, -- 103, 144
  ⟨.firstA, .first, true, .runEnd, 6⟩, -- 103, 5
  ⟨.laterW, .owner, false, .emptyAfter, 2⟩, -- 104, 143
  ⟨.laterW, .freeOwner, true, .emptyAfter, 2⟩, -- 104, 144
  ⟨.laterW, .lateLong, false, .emptyHere, 2⟩, -- 104, 145
  ⟨.laterW, .firstLong, false, .vacancy, 2⟩, -- 104, 146
  ⟨.laterW, .firstOne, false, .block, 2⟩, -- 104, 147
  ⟨.firstW, .owner, true, .emptyAfter, 2⟩, -- 105, 143
  ⟨.firstW, .freeOwner, true, .emptyAfter, 2⟩, -- 105, 144
  ⟨.firstW, .lateLong, true, .emptyHere, 2⟩, -- 105, 145
  ⟨.firstW, .firstLong, true, .vacancy, 2⟩, -- 105, 146
  ⟨.firstW, .firstOne, true, .vertical, 2⟩, -- 105, 147
  ⟨.laterD, .alone, true, .any, 2⟩, -- 27, 156
  ⟨.laterD, .endOther, false, .any, 2⟩, -- 27, 149
  ⟨.laterD, .endAfter, false, .emptyBefore, 2⟩, -- 27, 148
  ⟨.firstA, .busy, true, .any, 2⟩, -- 154, 157
  ⟨.firstA, .afterD, true, .emptyBefore, 2⟩, -- 154, 43
  ⟨.laterA, .fresh, true, .any, 2⟩, -- 155, 7
  ⟨.laterA, .busy, false, .any, 2⟩, -- 155, 157
  ⟨.laterA, .afterD, false, .emptyBefore, 2⟩] -- 155, 43

end HP3D.Profile.Scene.Side.Table
