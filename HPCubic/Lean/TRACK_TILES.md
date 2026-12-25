# The remaining fixed drawings

[TrackTileShape](CubicHP/TrackTileShape.lean) checks the following
partition against each of the four optimizer catalogues. All tag
numbers are in that file. The counts concern recipe tags, so several
tags can share a geometric construction.

| Class | Tags | Edited gaps | Description |
| --- | ---: | --- | --- |
| `settled` | 12 | varies | Leads, join, delay, all padding, plain |
| `pairs` | 49 | 2 | Fixed, no dummy |
| `triples` | 11 | 3 | Fixed, no dummy |
| `flexible` | 3 | 2 or 3 | Tags 100, 148 and 149 |

Lean verifies the 75 entries are distinct, that each catalogue has
length 75 and contains every listed tag, and that the shape check
holds on every pattern in each catalogue. For all 63 remaining tags,
the anchor is zero. In the fixed cases, subtracting the number of
deleted positions from the length of the test list gives the edited
width. In the flexible cases, each pattern starts with three gaps,
deletes marker one and inserts a dummy exactly when the last original
gap is long. These three rules have no extra direct credit.

For a physical block, the [complete-fragment lemma](CubicHP/TrackCompact.lean)
ensures the whole slot group survives. The nonwaiting scan reads
exactly the length of its test list. Combining this with the slot
count transfers the bounds to the actual board. All gap lengths
remain unrestricted except for their physical label conditions.

## How to close one case

[TrackTileCases](CubicHP/TrackTileCases.lean) defines `TileRoute k`.
It asks for a polynomial-time evaluator on the actual input. The
geometry and score need only hold under `Job.Core`, `Job.Tile` and
the equation that the selected code is \(k\). In particular,
`Job.Tile.compact` supplies the bound of six original intervals,
and `Job.Tile.shape` records the class and the effective width.

`TileRoutes.of_family` accepts a common evaluator for any list of
tags. `TileRoutes.dispatch` builds one timed evaluator by testing
the current code and dispatching down a fixed finite list. The
empty list returns an arbitrary constant in polynomial time and
its correctness premise is impossible. The inductive step uses
the proved code decoder, the two timed evaluators and the case
split on membership. Thus the list length is independent of the
HP word. `tile_cases_suffice` combines the three lists with every
earlier stage of the approximation theorem. Its arguments are
still open.

## Independent geometry check

Run `python3 -B check_track_tiles.py` after the Lake build.
The script reads Lean's tag lists and forces the corresponding
Python moves on minimal and randomly stretched spacings. It checked
36,440 two-gap and 11,112 three-gap walks, 1,634,094 positions in
all. The checks cover deletion, dummy insertion, marker positions,
unit steps, injectivity, the strict outer slab and the required
score using only retained H times. This tests Python geometry.
Certification of the remaining site evaluators in Lean is separate.

An internal cut at marker two would be unsafe as a general rule.
In the sample all 11 three-gap tags touched its diagonal early.
Tags 8, 138, 139 and 154 went beyond it and tags 152 and 154
used its vertical column before the pin. Use the full three-gap
board for those cases, or prove a more specific separation lemma.
