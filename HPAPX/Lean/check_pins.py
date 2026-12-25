"""Count each gate in emission order, independent of the prefix formulas."""
import sys


def simulate(states, n, base, initial):
    pins = [("state", q) for q in states]
    pins.extend((i, s) for i in range(2*n + 1) for s in range(3))
    # Columns are blank, false, true. The last state may repeat.
    actions = (("move", "write", "move"), ("halt", "write", "write"))
    slots = {}
    pos = base
    for target in pins:
        if initial:
            pos += 1
        else:
            pos += 1  # constant false at the base of the disjunction
            for q in states:
                for action in actions[q]:
                    pos += 1  # conjunction of state and head
                    if target[0] == "state" or (target[0] == n and action == "write"):
                        pos += 1  # new literal, otherwise reuse a wire
                    pos += 2  # conjunction with output, then disjunction
        slots[target] = pos - 1
    return pos, pins, slots


stream = iter(sys.stdin)
layers = outputs = devices = repeats = selectors = outside = 0
for states in [(0, 1), (0, 1, 0)]:
    for n in range(7):
        for m in (2, 17, 73):
            for initial in (True, False):
                final, pins, slots = simulate(states, n, m, initial)
                assert next(stream).split() == ["L", str(final-m), str(final-m)]
                layers += 1
                for j, key in enumerate(pins):
                    assert next(stream).split() == ["P", str(slots[key]), str(slots[key])]
                    outputs += 1
                    repeats += int(key in pins[:j])
    for w in range(3):
        for t in range(5):
            pos, _, slots = simulate(states, w+t, 17, True)
            for radius in reversed(range(w, w+t)):
                pos, _, slots = simulate(states, radius, pos, False)
            expected = [str(pos-17), str(slots[w, 2])]
            assert next(stream).split() == ["D"] + 2*expected
            devices += 1
    def window_size(w, t):
        pos = simulate(states, w+t, 0, True)[0]
        for radius in reversed(range(w, w+t)):
            pos = simulate(states, radius, pos, False)[0]
        return pos

    for w in range(4):
        for s in range(2):
            for cutoff in (0, 2**w-1, 2**w, 2**w+1):
                scan = 1
                if cutoff.bit_length() <= w:
                    for _ in range(w):
                        scan += window_size(w, s) + 1
                branch = window_size(0, 1) + scan + 3
                count = branch
                for _ in range(2):
                    count += branch + 3
                assert next(stream).split() == ["C", str(count), str(count)]
                # Independently lay out the control gates from the inside out.
                # Machine subblocks are skipped by their scanned length.
                plans = []
                def window(radius, ticks, digit):
                    base = 2 + len(plans)
                    end, _, where = simulate(states, radius+ticks, base, True)
                    for r in reversed(range(radius, radius+ticks)):
                        end, _, where = simulate(states, r, end, False)
                    plans.extend([None] * (end-base))
                    return where[radius+digit, 2]

                def gate(a, b, op):
                    plans.append(["G", str(a), str(b), op])
                    return 1 + len(plans)

                def one_branch():
                    yes = window(0, 1, 0)
                    live = range(w) if cutoff < 2**w else range(0)
                    observed = {i: window(w, s, i) for i in reversed(live)}
                    acc = gate(1, 1, "1111")
                    for i in live:
                        acc = gate(observed[i], acc, "1101" if (cutoff >> i) & 1 else "0100")
                    result = gate(acc, gate(1, 1, "0000"), "0011")
                    return gate(yes, result, "0001")

                saved = []
                for flag in (1, 0):
                    saved.append((flag, gate(flag, one_branch(), "0001")))
                ans = one_branch()
                for flag, positive in reversed(saved):
                    ans = gate(positive, gate(flag, ans, "0100"), "0111")
                assert len(plans) == count and ans == count+1
                for expected in plans:
                    actual = next(stream).split()
                    if expected is not None:
                        assert actual == expected, (states, w, s, cutoff, actual, expected)
                        outside += 1
                assert next(stream).split() == ["O", str(ans)]
                selectors += 1
assert next(stream, None) is None
print(layers, "layers,", outputs, "pin locations including", repeats,
      "repeated names,", devices, "full windows,", selectors, "selectors,", outside, "control gates")
