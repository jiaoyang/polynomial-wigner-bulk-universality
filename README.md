# Bulk universality for polynomials of Wigner matrices

A Lean 4 formalization of the [45-page article](paper/polynomial_wigner_universality.pdf)
by Alice Guionnet, Jiaoyang Huang and Xiaoyu Wang.

[Theorem 1.4 in Lean](PolynomialWigner_Paper/Paper.lean#L17) ·
[Article and proof diagrams](audit/comparison/Article-and-Lean.pdf) ·
[All 39 results](audit/Results.md) · [Kernel check](audit/Replay.log)

The main theorem is `PolynomialWigner.Paper45.bulkWithIntensity`. It proves
convergence of the rescaled eigenvalue process and gives its limiting expected
count on a closed interval [a, b] as (b − a) / π. The
[convergence proof](PolynomialWigner_Paper/Universality.lean#L43) chooses a
single finite exceptional set for the polynomial before the symmetry class,
energy, probability space and input matrices. The proof derives the local
laws, loop estimates and existence of a minimal realization.

## Read the proof

| Resource | What to look for |
| --- | --- |
| [Comparison PDF](audit/comparison/Article-and-Lean.pdf) | The paper's argument alongside the Lean dependency diagrams |
| [Interactive comparison](audit/comparison/Explore-results.html) | Download the HTML file and open it locally to explore individual results |
| [Theorem index](audit/Results.md) and [dependency graph](audit/Graph.md) | Links from 39 numbered results to 41 primary Lean declarations, including three parts of Theorem 3.11 |
| [Elaborated types](audit/Types.txt) and [manuscript statements](blueprint/statements.json) | Exact hypotheses and conclusions for comparison |
| [Proof guide](#proof-guide) and [blueprint](blueprint/Wigner-Lean-blueprint.pdf) | How the formalization addresses gaps identified in the earlier development |

The default library [PolynomialWigner_Paper](PolynomialWigner_Paper.lean)
contains the paper proofs. [PolynomialWigner](PolynomialWigner.lean) preserves
the earlier development used for supporting results. The [original audit](blueprint/original/Wigner-audit.pdf)
and the blueprint describe that earlier state. For current proof status, see
the [verified declarations](audit/Results.csv).

## Build and verify

Use Git, Python 3 and Lean via elan. The [toolchain](lean-toolchain) pins Lean
4.19.0 and [Lake's manifest](lake-manifest.json) pins the dependencies. Run from
the repository root. A first build needs network access to fetch missing packages.
The first command downloads prebuilt mathlib files to speed up compilation.

```sh
lake exe cache get
lake build
```

For the full check run the following command. It includes the build of both
library roots, so the separate `lake build` above is optional.

```sh
python3 scripts/check.py
```

Fresh logs go to `.lake/verification/`. The recorded check passed on a clean
checkout with Lean 4.19.0. It used cached mathlib dependencies, rebuilt both
libraries and Bourgade–Huang from source, and replayed **14,887 theorem
constants** across 1,540 modules. Of these, 1,336 theorem constants belong to
`PolynomialWigner_Paper`.

1. The [build log](audit/Build.log) covers all 1,138 local library modules and
   402 Bourgade–Huang modules. The supporting library and dependency emitted
   linter warnings. The paper library compiled without warnings.
2. [Proof audit](audit/Verify.log) checks the transitive axioms of 85 declarations.
   [Verify.lean](audit/Verify.lean) requires specified proof dependencies and
   rejects six shortcuts from the earlier development.
3. [Kernel replay](audit/Replay.log) loads the compiled declarations from both
   local libraries and Bourgade–Huang. The [replay script](audit/replay.py)
   adapts Lean 4.19's installed replay procedure to call the kernel directly.
   It removes all three module families from the base, rejects safe project
   axioms, and skips unsafe and partial records. It checks every theorem's
   presence after replay and restricts the union of their transitive axioms
   to `propext`, `Classical.choice` and `Quot.sound`.

The check trusts the installed Lean kernel and the remaining base imports,
including mathlib. The [article comparison](audit/comparison/Article-and-Lean.pdf)
explains the mathematical correspondence between the manuscript and the formal
statements. Kernel checking establishes the Lean statements.

The [article](paper/polynomial_wigner_universality.pdf) is a byte-for-byte copy
of the supplied manuscript. Its SHA-256 digest is
`c590f7e2a8af6b4f9f118d64421fab7536ef2b1bc07ac6ed145d34e1f6446d55`.
[File checksums](audit/SHA256SUMS) cover the tracked files except the checksum
list itself.

## Reading the statement

* [Model.lean](PolynomialWigner/Model.lean) defines the free polynomial, real descent,
  self-adjointness on finite Hermitian tuples and the input laws. Upper triangular
  entries are independent as complex variables. A real and imaginary part of one
  entry can be dependent. The diagonal variance profile can vary with the entry.
  Measurability and integrability are explicit. Families use one probability space
  for all sizes with no assumption of independence across sizes.
* [LoopBridge.lean](PolynomialWigner_Paper/LoopBridge.lean) defines `BulkAt` using
  the positive finite vertical limit of the imaginary Stieltjes transform of the
  Fock spectral law. Its parameter y equals πρ(E). The scaled process uses all
  eigenvalues with algebraic multiplicity. Vague convergence is tested by bounded
  continuous functions on the counting-measure space with its compact-test topology.
* [PairTargets.lean](PolynomialWigner_Paper/PairTargets.lean) defines the shared
  strip, tests, stability equation and the two rates. Positive widths and
  bijectivity are part of the conclusion. Pencil dimension is auxiliary size
  plus one. The paper's first coordinate has Lean index 0.
* The target is the counting marginal of the rational Gaussian β bulk limit in
  Bourgade–Huang, pinned at `e7643d52845c8d6c0564ee7f326dd578a68cd208`.
  The characterization and Gaussian convergence come from that formal development.
  The new project proves the intensity and uses β = 1 or 2 for Wigner inputs.
  It does not separately derive the Gaussian matrix eigenvalue Jacobian.

## Proof guide

* Lemma 2.7 is `Level.levelInvariant` (file then declaration). The rank-one shift
  starts from a polynomial Schur certificate at the given pencil.
* Lemma 2.8 is `Kernel.noCommonKernel`, including the empty auxiliary space.
* Proposition 2.9 is `Existence.minimalExists`. The polynomial inverse, minimality,
  and conditional real coefficients belong to one and the same pencil.
* Lemma 2.10 is Schur.schurIdentities. WardOrder.lean gives both
  inequalities as quadratic forms for signed heights. Affine.lean gives
  the derivative and two-point resolvent identity.
* See Generic.lean for the physical branch (3.1), finite exceptional set (3.8),
  implication from normalized irreducibility (3.9), and free Bertini (3.11a).
* Lemma 3.10 is proved in Determinants.lean, including generic and complex forms.
* AlgebraicInputs.lean proves 3.11b (`genericAtoms`), 3.12 (`normalizedIrreducible`),
  and 3.3 (`genericRS`). See blueprint/GenericAtoms.md for the incidence argument.
  The proof uses a single invariant projection and its dual in place of a maximal
  flag. The two determinant factors yield the same contradiction.
* AllSizeNilpotence.lean proves 3.11c by testing at the coefficient dimension.
* Boundary.lean proves boundaryValues (3.6) with the Stieltjes identity
  and holomorphy explicit. TwoPoint.lean proves twoPoint (3.7) on one common
  strip for the given realization. See TraceStability, Persistence,
  StabilityStrip, MixedBounds, SignPairs and Dual for the proof.
* Ordinary.lean proves oneLaw (4.1) with a joint measurable event.
* Defect.lean proves 4.4 with only the GUE subtraction. Covariance.lean
  proves 4.6 including both orientations and the physical transpose.
* Ward.lean proves 4.5 on a single event, using the two signed
  quadratic-form bounds through Point.lean. Chains.lean gives A.2.
* Jets.lean proves derivativeCuts (A.3). The directions are real parameters
  along ordered insertions. Observable.lean identifies the fluctuation
  after cyclic rotation and elimination of W. Parity.lean proves A.4 on
  the link lists used by Cuts.lean. Orientation.lean expands the actual
  real and imaginary directions into ordered insertions.
* Disk.lean and Localization.lean prove A.1. The replacement estimate
  holds on a fixed small disk. The summed remainder uses the bivariate
  real cumulant expansion and bounds absolute values before summing.
  ActualTests.lean proves genuine mixed differentiability for arbitrary
  powers m,n. Choose (p-1,p) for 4.7 or (0,0) for 4.3. The exceptional
  event is controlled by Cauchy–Schwarz, with a separate polynomial
  bound from RoughPoint.lean and TestGrowth.lean. No cutoff derivative
  hypothesis is used.
* Higher.lean proves A.5(a,b) for the mixed entry cumulant coefficients.
  HigherBound.lean gives the estimate from just the two extreme powers.
  OddCuts.lean and SiteBound.lean sum one opposite-index link before
  summing the actual coordinate pairs. In the third cumulant, either the
  marked cycle is odd or one fluctuation factor is differentiated once.
  The latter derivative has no split-trace term.
* Moments.lean proves 4.7 for the literal normalized trace, with a common
  size threshold for both tests and the entire strip. Leading.lean proves
  exact Gaussian cancellation, CovSource.lean controls the transpose and
  diagonal profile, FirstEnergy.lean and PowerEstimate.lean handle the
  derivative on the powers. MomentIdentity.lean and LeadingMean.lean
  combine these estimates. Absorb.lean closes the moment inequality.
* TwoLaw.lean proves 4.2. GridEvent.lean and GridTransfer.lean extend
  the moment bound to a uniform source estimate before stability inversion.
  PairResidual.lean treats the mixed trace by the difference quotient.
* RegularHS.lean proves 4.8 for independent heights by two signed Ward
  inequalities and the four reflected traces. RegularMean.lean proves 4.3
  and certifies PairTarget on one common strip. The three rates are
  computed in MeanRates.lean. DualRest.lean and MeanCorrection.lean
  estimate the nonfluctuating terms and the covariance error separately.
* Coordinates.lean proves 5.1 with the sharp dimension factor and
  Global.lean proves 5.4 in the Euclidean operator norm. WindowLimit.lean
  and MeasurableWindow.lean treat the closed interval via rational
  approximants, including multiple eigenvalues and endpoint atoms.
* WeakQUE.lean proves 5.2 for every positive size, using the expectation
  of the window sum. WindowMean.lean proves integrability at all sizes.
  PositiveTrace.lean uses the four signed means before estimating them.
* MicroBounds.lean proves 6.5, including simultaneous control at the reference
  height and unconditional moment bounds on the derivatives.
* Profile.lean and Reduction.lean prove 6.6 and 6.7 on the same event, using
  the diagonal window energy and both boundary equations.
* SpectralCorrections.lean proves 6.8. The argument also covers a complex
  Schur pencil for a real polynomial. LiftEquation.lean compares two inputs,
  one of which can be nonsymmetric. RealCompression.lean takes the limit of
  a real matrix-unit perturbation. CompressedTranspose.lean uses this reality
  only for compressed matrix elements. CorrectionBasis.lean shows that the
  resulting change of eigenbasis preserves the window sum.
* Corrections.lean proves 6.9 on the shared event, with separate near and far
  terms and the original window error. SchwingerDyson.lean proves 6.4 by removing
  the diagonal correction in expectation. ProjectedSymmetry.lean supplies the
  real compression needed for the contraction.
* LoopMean.lean uses the expectation of the full window sum from 5.2.
  Loop.lean proves 6.1 uniformly on compact sets for every exponent between 0
  and 1/10. This discharges the intermediate `PhysicalLoops` obligation in
  LoopBridge.lean. The conditional assembly in AlgebraicInputs.lean is retained
  for comparison. Universality.lean proves 6.3 and 1.4 directly.
* Characterization.lean proves 6.2 first with pointwise vanishing, then with
  the manuscript's uniform hypothesis. Stationary.lean translates finite
  Gaussian configurations and their loops. MeanMeasure.lean identifies the
  resulting mean measure up to a scalar. PoissonMean.lean and IntensityFactor.lean
  integrate the Poisson kernel and bound the centered transform at two heights.
  This fixes the scalar, even allowing a linear term in the Nevanlinna function.
  Intensity.lean gives the measure identity and expected counts on intervals.
* Specializations.lean gives 3.6 directly on the physical branch under (R) and
  4.8 for the normalized Gram trace, deriving its high-probability event from
  the Wigner hypotheses. Paper.lean gives the combined theorem.
