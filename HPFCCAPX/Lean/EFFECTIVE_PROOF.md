# Effective rational factors in both directions

[Effective.effective](FccHP/EffectiveMain.lean) proves primitive recursiveness for a pair of total functions on natural-number pairs, for every integer baseline bound $b\ge2$. For any $R>1$ a name $(p,q)$ represents $R$ when $q>0$ and $p/q=R-1$. Every rational in the domain has a name. A name determines its rational uniquely, and the same rational may have several names. The outputs name the [strictly increasing factor map and its inverse](THRESHOLD_PROOF.md). Applying both transformations in either order returns the original rational, with no requirement to reduce intermediate fractions.

## Why the search is bounded

Let $x=p/q>0$ and consider either decreasing sequence of breakpoints $s$. If $x>s_0$, translate by the difference of the two initial breakpoints. Otherwise take the greatest $i\le q$ with $x\le s_i$. The set contains zero. If $i<q$, maximality gives $s_{i+1}<x$. If $i=q$, then

$$s_{q+1}\le 2^{-q}<1/q\le p/q.$$

This proof works for an unreduced input. The selected interval is open on its lower end and closed on its upper end, fixing the convention at a breakpoint. [Effective.band](FccHP/EffectiveSearch.lean) proves the result directly for bounded natural search. The interval is unique by strict decrease. When the requested factor is below the baseline guarantee, subtracting one from the source interval index with saturation at zero gives exactly the level used by the word compiler. This is [plan_eq](FccHP/EffectiveMain.lean).

## Arithmetic

The [parameter proof](FccHP/EffectiveNat.lean) uses primitive recursion for powers of two and the iterated exponent recurrence. The level, threshold count, precision and both breakpoint sequences are therefore available by primitive recursion for fixed $b$. Compare fractions by cross multiplication. Addition, multiplication, subtraction of a smaller fraction and inversion of a positive fraction all have proved [representation lemmas](FccHP/EffectiveFraction.lean).

For $a<x\le b'$ with corresponding target endpoints $c<d$, output

$$c+(x-a)(d-c)(b'-a)^{-1}.$$

The ordering discharges every subtraction and positivity condition. Above the top interval the translated result is the top output plus a nonnegative increment. [map_ok](FccHP/EffectiveMap.lean) identifies this calculation with the rational conversion in both directions. Composing with the inverse identities proves the round trips.

The reduction asks for computability of the factor transformation. The polynomial running-time obligations on instances are for each fixed factor. The sizes of the real dyadic denominators preclude a practical direct run. The independent script `python3 -B effective_check.py` uses a smaller target sequence and compares both directions with exact rational arithmetic, including unreduced inputs and breakpoint equalities. It checked 2,400 conversions and 2,400 indices. The Lean theorem uses the actual precision sequence.
