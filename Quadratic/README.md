# Quadratic teaching cost and exact unlabeled compression

[Quadratic.main](../Quadratic.lean) gives one finite binary class for every sufficiently large integer `d`. Its VC dimension is exactly `d`. For absolute positive constants `c` and `C`, a common cost `r` satisfies `c d² ≤ r ≤ C d²`. The [formal statement](Geometry/Goal.lean) includes all of the following conclusions on that class.

- Every row has teaching dimension `r` and a teaching set of `r` positive examples. The minimum, maximum, recursive and no-clash teaching dimensions all equal `r`.
- Stable compression requires at least `r` retained observations. The [auxiliary-message version](Consequences.lean) allows arbitrary auxiliary data and arbitrary binary predictions. It requires accuracy on complete rows and unchanged predictions on every restriction between a complete row and its retained subgraph.
- Ordinary unlabeled compression has optimal size `d`. A labeled scheme retains at most `d` observations with zero extra bits. Every labeled scheme retaining at most `a` observations and `b` extra bits satisfies `d ≤ 87(a+b)`. These decoders may predict outside the class.
- Every consistent restriction to `s` sites has at least `2^max(r−s,0)` extensions, and every `d+1` sites miss a labeling.

[Quadratic.fraction](../Quadratic.lean) gives all these conclusions with `r = k+1` and a [uniform estimate](Geometry/Fraction.lean) for every non-clashing assignment and every prediction-stable scheme. At most a fraction `ε = (k¹¹+1)/2^(k²)` of the rows receive fewer than `r` observations, and the uniform mean cost is at least `r(1−ε)`. The estimate also holds with arbitrary auxiliary data by `Quadratic.fraction_auxiliary`.

## Proof guide

| Step | Declaration |
| --- | --- |
| Simultaneous forbidden sets and letter injections | [Quadratic.masks](MaskProof.lean) |
| Prefix counting and terminal strings | [Counts.pressure](Counts/Pressure.lean), [Counts.oracle](Counts/Oracle.lean) |
| Multiple blocks above the first positive anchors | [Anchored.profile_cover](Survival/Profile.lean) |
| Affine tests for singleton blocks | [Tests.probe](Law/Reduction.lean), [Quadratic.offsets](OffsetProof.lean) |
| Encoding and common extension of records | [Encode.short](Encode/Packet.lean), [Quadratic.rules](Rules.lean) |
| Hamming construction and counting short rows | [Rule.core](Geometry/Core.lean), [Mobile.count](Geometry/Fraction.lean) |
| Shared cube and private copies | [Copies.ordinary](Geometry/PrivateCode.lean), [Sharp.pad](Geometry/Transfer.lean) |

## Checking the proof

Run from the directory containing `lakefile.toml`. Lean and Mathlib are pinned to 4.33.0. The first command retrieves Mathlib’s cache on a fresh checkout.

```sh
lake exe cache get
lake build Quadratic
lake env lean Checks/Quadratic.lean
lake env leanchecker --verbose --fresh Quadratic
```

[Checks/Quadratic.lean](../Checks/Quadratic.lean) restates both conclusions using finite sets, labeled samples and explicit encoder and decoder functions. Its theorems are `QuadraticVerification.simultaneous` and `QuadraticVerification.quantitative`. The expected axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the compiled theorem and all imports in a fresh Lean kernel environment.
