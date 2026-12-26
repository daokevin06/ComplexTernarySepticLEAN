# Complex ternary septics

The top-level result is `TernarySeptic.maximum_waring_rank` in [TernarySeptic.lean](TernarySeptic.lean).

```lean
theorem maximum_waring_rank : IsGreatest (Set.range waringRank) 17
```

The domain of `waringRank` is the space of homogeneous degree-seven polynomials in three variables over ℂ. Its value is the least number of weighted seventh powers of linear forms summing to the input. The theorem `rankLE_iff_powers` absorbs each complex weight into its linear form.

## Proof structure

- [Basic](TernarySeptic/Basic.lean) defines `Septic`, `RankLE` and `MaximumIs17`. The last predicate requires both a uniform upper bound and a septic admitting no expression of length sixteen.
- [Lower](TernarySeptic/Lower.lean) rules out sixteen summands for `xy²z⁴ + y⁶z`. [LowerWitness](TernarySeptic/LowerWitness.lean) verifies a seventeen-term expression for the same form.
- [Cases](TernarySeptic/Cases.lean) uses reduced apolar equations to settle the general case and isolates the double-line and repeated-cubic systems.
- [DoubleLine](TernarySeptic/DoubleLine.lean) handles a quadratic double line. [MiddleRank](TernarySeptic/MiddleRank.lean) proves the two possible middle ranks in the remaining cubic systems.
- [Eight](TernarySeptic/Eight.lean) handles middle rank eight. [NineWidth](TernarySeptic/NineWidth.lean) gives the two-power construction on a component with one-dimensional quartic restriction.
- [Mixed](TernarySeptic/Mixed.lean) and [TripleBound](TernarySeptic/TripleBound.lean) settle the remaining middle-rank-nine cases. The triple-contact argument uses a quartic and two quintics, with the degree-seven dimension count in [ResidualDimension](TernarySeptic/ResidualDimension.lean).
- [Upper](TernarySeptic/Upper.lean) assembles the cases. The root module proves `maximum_upper`, `maximum_is_17` and the greatest-element statement.

## Verification

Use the Lean version specified in `lean-toolchain` and the pinned Mathlib dependency.

```sh
lake exe cache get
lake build
lake env lean TernarySeptic.lean
```

GitHub Actions builds the library, checks all tracked Lean sources for proof placeholders and custom axioms, and prints the axiom dependencies of the results in the root module.
