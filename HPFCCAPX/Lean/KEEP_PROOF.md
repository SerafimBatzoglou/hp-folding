# Retaining an input across an arbitrary polynomial-time computation

[Keep.source](FccHP/KeepSource.lean) proves that one polynomial-time TM0
on raw input u produces the exact binary description `(A.input u).pack`.
The algorithm computes its own baseline. [Keep.withFold](FccHP/KeepSource.lean)
also computes the description in the first component of a pair while
preserving the entire second component. Neither theorem requires validity
of u or of the fold.

## A general construction

Let M transform v to a in at most T steps. Given a second string u to
save, prepare the following raw binary input using [Keep.prepare](FccHP/KeepFrame.lean).

    frame(u)   1^T 0   v

Here frame(u) prefixes each bit by 1 and appends 0. It therefore has
length 2|u|+1. The [driver](FccHP/KeepDevice.lean) skips this frame and
erases the T+1 unary symbols. It begins M at the first cell of v, or
the adjacent blank if v is empty. Only M's finite support and a fixed
set of control states are needed.

### Why the copy survives

[Gap](FccHP/KeepGap.lean) relates two tapes. The current symbol and right
half agree. A finite list w of length m represents the left half of the
standalone tape. The wrapped tape has the same list followed by the
reversed frame. All tape lists are read outward from the head, with
unbounded blank padding. At entry m = T+1, with w entirely blank.

A write leaves w unchanged. A right move prepends the old symbol to w.
A left move removes its first element and takes it as the new head.
[Keep.follow](FccHP/KeepSim.lean) proves by induction that during k ≤ T
steps these two executions take the same actions and

    T + 1 − k ≤ m ≤ T + 1 + k.

In particular the head never enters the frame. When M halts the left
half of the standalone output tape is blank, hence every element of w
is blank. The output head may have moved from its starting coordinate.
We have m = n+1 for some 0 ≤ n ≤ 2T.

### Rejoining the two strings

The driver moves left once and writes 0. It sweeps left filling the
remaining n blanks by 1 until it sees the saved frame. It rewinds across
the frame and stops at its first cell. [Keep.complete](FccHP/KeepRun.lean)
proves that the entire tape is the canonical output

    frame(u)   1^n 0   a

with no other nonblank cells. The exact step count is
4|u| + 2T + 2n + k + 8, at most 7L + 8 for prepared input length L.
For T = 0 the single erased cell suffices for the marker.

The final [bit computation](FccHP/KeepSkip.lean) counts the nonempty
all-one prefixes of the second component. A prefix is all ones precisely
when the sum of its bits equals its length. Every prefix longer than n
contains the zero marker and has a strictly smaller sum. Dropping the
count plus one therefore recovers a for all a, including an empty string
or a string of ones. The internal choice of n in [Keep.wrap](FccHP/KeepCompose.lean)
is a proof of what is written on the tape. The transition function never
receives n or an oracle for it.

## Using the construction

[Keep.retain](FccHP/KeepPair.lean) takes u = v and T the polynomial time
bound evaluated at |v|. [Keep.right](FccHP/KeepPair.lean) keeps one
component and processes the other. A verified swap gives [Keep.left and
Keep.both](FccHP/KeepProduct.lean). These are closure results for the
actual paired encoding.

Apply retention to the source baseline and compose it with
[Net.machine](NET_PROOF.md). Its exactness theorem identifies the output
on the resulting pair. For fold recovery, apply this composed machine
on the left and keep the proposed fold on the right.
[Keep.endPoints](FccHP/KeepSource.lean) gives the composition rule for
the remaining two algorithms for a fixed factor. It is **conditional**
on polynomial-time implementations of Format.instanceMap and
Format.solutionMap. See the [time plan](TIME_PLAN.md) for their scope.

## Independent check

Run `python3 -B keep_check.py`. [KeepCheck.lean](KeepCheck.lean) exports
the wrapper transitions for each of the six possible actions, including
halt, and all tape symbols. Python executes them on a sparse two-way
tape, supplying the simulated actions from scripts and independently
predicting the exact output tape, head location and step count. The
47,523 cases took 2,742,602 transitions. For positive T, 372 cases
attained n = 0 and 372 attained n = 2T. These tests check the wrapper.
The Lean proof covers arbitrary supported source machines, the string
preparation and removal stages, and their composition.
