# Quadratic lower bounds for recursive teaching, no-clash teaching and stable sample compression

Fabricio Benevides, Arthur da Cunha, Allen Ibiapina, and Rafael Fernandes Moura

The results are stated, without proofs, in the announcement [announcement.pdf](announcement.pdf).

For every sufficiently large $d$, there is a finite binary concept class of VC dimension $d$ whose individual, minimum, recursive and no-clash teaching dimensions all equal the same number $r$, with $c d^2 \le r \le C d^2$ for absolute constants $c, C > 0$. Every stable sample compression scheme for this class has size at least $r$, while ordinary unlabeled sample compression has optimal size exactly $d$.

The [Lean 4 proof](Quadratic.lean) is available here. The main theorem is `Quadratic.main`, which states `Quadratic.Goal`:

```lean
theorem Quadratic.main : Quadratic.Goal

def Quadratic.Goal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (n r : ℕ) (Y : Finset (Finset (Fin n))),
      c * (d : ℝ)^2 ≤ r ∧ (r : ℝ) ≤ C * (d : ℝ)^2 ∧ Quadratic.Bounds Y d r
```

`Quadratic.Bounds` ([Quadratic/Geometry/Goal.lean](Quadratic/Geometry/Goal.lean)) lists the conclusions on the class `Y`: VC dimension `d`, the four teaching dimensions equal to `r`, stable compression of size at least `r`, labeled and unlabeled compression, and the bounds on extensions of consistent samples.

[Checks/Quadratic.lean](Checks/Quadratic.lean) restates the conclusions independently of the project's own definitions, using finite sets, labeled samples and explicit encoder and decoder functions (`QuadraticVerification.simultaneous` and `QuadraticVerification.quantitative`). `Quadratic.fraction` gives the same conclusions with `r = k + 1` and a uniform bound on the fraction of rows that receive fewer than `r` observations. `GraphTeaching.Samples.nctd_le_ssc` bounds the no-clash teaching dimension by the stable compression size. A guide to the proof is in [Quadratic/README.md](Quadratic/README.md).

## Check the proof

Lean and Mathlib are pinned to 4.33.0.

```sh
lake exe cache get
lake build Quadratic
lake env lean Checks/Quadratic.lean
```

The second command checks the proof. The third checks the independent restatement and prints the axioms of its two theorems; they are `propext`, `Classical.choice` and `Quot.sound` only.
