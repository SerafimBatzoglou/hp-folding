# Producing raw strings in polynomial time

[Stream.Spec.machine](FccHP/StreamMachine.lean) translates a paired-input string function given by bounded sums to a polynomial-time single-tape TM0 with raw output. This extends the [scalar compiler](MACHINE_PROOF.md). It applies to strings of polynomial length whose numerical value may be exponentially large.

## What the compiler accepts

One closed term computes the length $n$ on the two input strings. A second term sees the same strings with its free variables initialized to output index $i$. For $0\le i<n$ its answer must be the bit at $i$. The two terms must fit the fixed scratch registers, starting at 6 and 9 respectively and ending below 100. [Stream.Spec.unary](FccHP/StreamInput.lean) handles a single raw input by one move left and one write of zero. The resulting tape is precisely the pairing of the empty string and that input.

## Store and time proof

1. Run the paired-input prelude and the length term. Keep both input arrays. Store the length in register 6. Reserve a buffer at address $r$ equal to the sum of the two array end addresses. Both arrays end at or before $r$.
2. Generate bits in order. The [segment invariant](FccHP/StreamSegment.lean) preserves registers below 8, the index in 8, the already written prefix, and all cells at or above 100 outside the prefix. The [loop proof](FccHP/StreamLoop.lean) composes this with a bit computation using temporary registers from 9 onward. In particular [input_safe](FccHP/StreamSetup.lean) keeps both input arrays available at every iteration.
3. Append 0 and 1 so the library's producer accepts the tape even for an empty string or one ending in zeros. Copy to the fixed output address 100 in increasing order. The [relocation proof](FccHP/StreamCopy.lean) allows overlap. At step $i$ the source at $r+i$ lies at or beyond $100+i$, so previous writes leave it intact. Publish the base and length.
4. With scalar budget $s$ for the length term $x$, the [budget proof](FccHP/StreamBudget.lean) uses $s+s+(s+2)+P_y(P_x(0))$ in the polynomial notation of the term compiler. The first two terms bound the buffer base, the next covers the framed length, and the last bounds each bit computation since its index is below the length. The bounded-loop compiler checks loop bounds, addresses and numerical operands as it translates the program to polynomial-time TM0.
5. Strip exactly two final symbols. For one symbol the [five-state tape machine](FccHP/FinishTape.lean) scans to the end, erases the last bit, then rewinds to the start of the remainder. [Finish.returned](FccHP/FinishRun.lean) gives exactly $3m+2$ transitions for input length $m\ge1$. This includes the case $m=1$. Composition twice yields [Finish.raw](FccHP/FinishRaw.lean), preserving every data bit. No framing bit becomes part of the FCC word.

## Consequences for the reduction

* [Stream.easy](FccHP/StreamRealize.lean) supplies both total polynomial-time machines whenever the desired approximation factor $R$ is at least the source guarantee $b$. They output HPPH and apply the baseline solver to the first component of the paired input. On valid source instances these agree with the general reduction for every fold string. The baseline is itself within $R$ of each competitor.
* [Stream.restore](FccHP/StreamRestore.lean) gives the final witness conversion in polynomial time at **every** ratio. For each position, count the ones strictly later, test whether this count is positive, and sum these tests. The result is the index of the final one or zero in its absence. Emit the prefix of this length. The theorem final_pass proves agreement with the source solution map after the circuit decoder. It uses the exact length of that decoder's result, including its fallback on malformed fold strings.

The [main complexity obligations](TIME_PLAN.md) concern the intervening construction and recovery when $1<R<b$.

## Independent tests

Run `python3 -B stream_check.py`. Python interprets the two transition tables and seven exported register programs, checking the entire output tape, halt state and head position. The programs include both projections, HPPH, delimiter removal, a quadratic-length output to force overlapping buffers, and [dimension and padding tests](LAYOUT_PROOF.md). The test corpus has 970 pairs and covers 6,790 RAM runs, 19 overlapping copies and 14,550 tape runs.
