# Formalization audit

The 39 numbered results have 41 primary declarations because Theorem 3.11 has three parts. The main convergence proof reaches **31 of 41** including itself. Each row below links to its Lean source. The other ten declarations have separate proofs. The final column identifies related results, including the stronger forms used internally.

[Dependency diagram](Dependencies.svg) · [All results in Mermaid](Graph.md) · [Proof log](Verify.log) · [Elaborated types](Types.txt) · [Statement register](../blueprint/statements.json) · [Updated CSV](Results.csv)

## What Lean checked

All 85 audited declarations passed the axiom and dependency checks. Across them Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The audit rejects the six older shortcuts named in [Verify.lean](Verify.lean), including both old endpoints, two approximate hierarchy proofs and the mesoscopic maximum theorem. It also requires specific positive dependencies in the new proof. The audit walks proof values through the three project module families. The axiom test uses Lean’s full transitive collection.

The proof of [`bulk`](../PolynomialWigner_Paper/Universality.lean#L43) reaches 8,860 project declarations including itself. With [`bulkWithIntensity`](../PolynomialWigner_Paper/Paper.lean#L17) the count is 8,912. Imported mathlib declarations are outside these counts. A reference to a theorem can pass through definitions or other helper proofs. An import alone creates no edge.

The [kernel replay](replay.py) covered both local libraries and their Bourgade–Huang imports.

~~~text
1540 modules. Skipping 8311 unsafe or partial records.
Transitive axioms across all theorem constants: #[propext, Quot.sound, Classical.choice]
PolynomialWigner_Paper 1336, PolynomialWigner 9324, BourgadeHuang 4227
PASS replayed 14887 theorem constants including 1336 from PolynomialWigner_Paper.
PASS found all 1138 local library modules in replay.
~~~

The replay uses the installed Lean kernel with mathlib and other base libraries already imported. It rejects safe project axioms, skips unsafe and partial constants, and checks the transitive axiom set across all replayed theorems. The tests verify Lean statements and recorded dependencies. Correspondence with the manuscript also requires checking the mathematical definitions and the section hypotheses.

## Theorem index

“Used” includes the main declaration itself. “Separate” means the primary name is outside its proof closure. The final column includes supplementary proofs, some used in the closure and some independently checked. See the [proof guide](../README.md) for the changes from the earlier repository.

| Result | PDF page | Primary Lean declaration | In `bulk` | Related declarations |
|---|---:|---|---|---|
| 2.7 · Level invariance | 10 | [`levelInvariant`](../PolynomialWigner_Paper/Level.lean#L88) | Separate |  |
| 2.8 · No common kernel | 11 | [`noCommonKernel`](../PolynomialWigner_Paper/Kernel.lean#L50) | Used |  |
| 2.9 · Minimal linearization | 11 | [`minimalExists`](../PolynomialWigner_Paper/Existence.lean#L172) | Used |  |
| 2.10 · Schur decomposition | 12 | [`schurIdentities`](../PolynomialWigner_Paper/Schur.lean#L48) | Used |  |
| 3.1 · Matrix Dyson equation | 13 | [`physicalMDE`](../PolynomialWigner_Paper/Generic.lean#L18) | Used |  |
| 3.6 · Boundary values | 15 | [`boundaryValues`](../PolynomialWigner_Paper/Boundary.lean#L84) | Separate | [`physicalBoundary`](../PolynomialWigner_Paper/Specializations.lean#L15) |
| 3.7 · Two-point stability | 16 | [`twoPoint`](../PolynomialWigner_Paper/TwoPoint.lean#L71) | Separate | [`assembleTwoPoint`](../PolynomialWigner_Paper/TwoPoint.lean#L34) |
| 3.8 · Generic (R) | 17 | [`genericR`](../PolynomialWigner_Paper/Generic.lean#L36) | Used |  |
| 3.9 · Irreducibility gives (S) | 19 | [`irreducibleS`](../PolynomialWigner_Paper/Generic.lean#L40) | Used |  |
| 3.10 · Determinant identity | 19 | [`detIdentity`](../PolynomialWigner_Paper/Determinants.lean#L138) | Used | [`genericDetIdentity`](../PolynomialWigner_Paper/Determinants.lean#L170) |
| 3.11 · Algebraic inputs (a–c) | 20 | [`freeBertini`](../PolynomialWigner_Paper/Generic.lean#L71), [`genericAtoms`](../PolynomialWigner_Paper/AlgebraicInputs.lean#L25), [`allSizeNilpotence`](../PolynomialWigner_Paper/AllSizeNilpotence.lean#L79) | Used |  |
| 3.12 · Normalized pencil irreducibility | 20 | [`normalizedIrreducible`](../PolynomialWigner_Paper/AlgebraicInputs.lean#L30) | Used |  |
| 3.3 · Generic (R) and (S) | 14 | [`genericRS`](../PolynomialWigner_Paper/AlgebraicInputs.lean#L41) | Used |  |
| 4.1 · One-resolvent local law | 22 | [`oneLaw`](../PolynomialWigner_Paper/Ordinary.lean#L109) | Used |  |
| 4.4 · Defect identities | 23 | [`defectIdentities`](../PolynomialWigner_Paper/Defect.lean#L52) | Used |  |
| 4.5 · A priori estimates | 23 | [`priorBounds`](../PolynomialWigner_Paper/Ward.lean#L56) | Used |  |
| 4.6 · Covariance identities | 24 | [`covarianceIdentities`](../PolynomialWigner_Paper/Covariance.lean#L42) | Separate | [`directions`](../PolynomialWigner_Paper/Covariance.lean#L10), [`covariancePair`](../PolynomialWigner_Paper/CovSource.lean#L15) |
| A.2 · Chain estimates | 39 | [`chainBounds`](../PolynomialWigner_Paper/Chains.lean#L107) | Used |  |
| A.3 · Derivatives | 39 | [`derivativeCuts`](../PolynomialWigner_Paper/Jets.lean#L59) | Used |  |
| A.4 · Parity | 40 | [`productParity`](../PolynomialWigner_Paper/Parity.lean#L72) | Separate | [`Cycle.parity`](../PolynomialWigner_Paper/Parity.lean#L40) |
| A.1 · Entry perturbations | 38 | [`entryRemainder`](../PolynomialWigner_Paper/Localization.lean#L14) | Used | [`replacementDisk`](../PolynomialWigner_Paper/Disk.lean#L29), [`radius_small`](../PolynomialWigner_Paper/Disk.lean#L22) |
| A.5 · Higher-order cumulants | 40 | [`higherCumulants`](../PolynomialWigner_Paper/Higher.lean#L42) | Separate | [`higherBound`](../PolynomialWigner_Paper/HigherBound.lean#L40) |
| 4.7 · Fluctuation moments | 25 | [`fluctuationMoment`](../PolynomialWigner_Paper/Moments.lean#L27) | Separate | [`momentCore`](../PolynomialWigner_Paper/MomentCore.lean#L26) |
| 4.2 · Two-resolvent law | 22 | [`twoLaw`](../PolynomialWigner_Paper/TwoLaw.lean#L79) | Separate | [`twoEvent`](../PolynomialWigner_Paper/TwoLaw.lean#L31) |
| 4.8 · Regular-chain HS norm | 27 | [`regularHS`](../PolynomialWigner_Paper/RegularHS.lean#L52) | Used | [`regularGramLaw`](../PolynomialWigner_Paper/Specializations.lean#L43) |
| 4.3 · Regular chains in expectation | 22 | [`regularMean`](../PolynomialWigner_Paper/RegularMean.lean#L92) | Separate | [`meanStrip`](../PolynomialWigner_Paper/RegularMean.lean#L26) |
| 5.1 · Dₙ and regular tests | 29 | [`regularCoordinates`](../PolynomialWigner_Paper/Coordinates.lean#L44) | Separate | [`windowError_eq_sum`](../PolynomialWigner_Paper/Window.lean#L30) |
| 5.4 · Global overlaps | 30 | [`globalOverlaps`](../PolynomialWigner_Paper/Global.lean#L33) | Used |  |
| 5.2 · Weak QUE | 29 | [`weakQUE`](../PolynomialWigner_Paper/WeakQUE.lean#L33) | Used | [`windowMean`](../PolynomialWigner_Paper/WindowMean.lean#L75) |
| 6.5 · Microscopic bounds | 33 | [`microBounds`](../PolynomialWigner_Paper/MicroBounds.lean#L32) | Used |  |
| 6.4 · Schwinger–Dyson equation | 32 | [`schwingerDyson`](../PolynomialWigner_Paper/SchwingerDyson.lean#L33) | Used | [`projectedSymmetry`](../PolynomialWigner_Paper/ProjectedSymmetry.lean#L47) |
| 6.6 · Microscopic profile | 33 | [`profile`](../PolynomialWigner_Paper/Profile.lean#L46) | Used |  |
| 6.7 · Quadratic reduction | 33 | [`quadraticReduction`](../PolynomialWigner_Paper/Reduction.lean#L66) | Used |  |
| 6.8 · Spectral corrections | 35 | [`spectralCorrections`](../PolynomialWigner_Paper/SpectralCorrections.lean#L19) | Used | [`realCompression`](../PolynomialWigner_Paper/RealCompression.lean#L29) |
| 6.9 · Correction terms | 35 | [`corrections`](../PolynomialWigner_Paper/Corrections.lean#L19) | Used | [`basisWindow`](../PolynomialWigner_Paper/CorrectionBasis.lean#L37) |
| 6.1 · Microscopic bulk loop equations | 31 | [`loopRate`](../PolynomialWigner_Paper/Loop.lean#L20) | Used | [`gapMean`](../PolynomialWigner_Paper/LoopMean.lean#L34), [`physicalLoops`](../PolynomialWigner_Paper/Paper.lean#L11) |
| 6.2 · Bourgade–Huang characterization | 31 | [`characterization`](../PolynomialWigner_Paper/Characterization.lean#L37) | Used | [`characterizationWithIntensity`](../PolynomialWigner_Paper/Intensity.lean#L35), [`sineIntensity`](../PolynomialWigner_Paper/Intensity.lean#L21) |
| 6.3 · Universality at regular energy | 31 | [`regularEnergy`](../PolynomialWigner_Paper/Universality.lean#L16) | Used |  |
| 1.4 · Bulk universality | 5 | [`bulk`](../PolynomialWigner_Paper/Universality.lean#L43) | Used | [`bulkWithIntensity`](../PolynomialWigner_Paper/Paper.lean#L17) |

## How the separate proofs relate to the main argument

* **2.7** proves level invariance independently. The kernel argument can use the original minimality witness at its given level.
* **3.6** packages boundary properties in one theorem. The main argument uses boundary and density lemmas individually. The physical specialization obtains the strip and the Stieltjes identity from (R) and the realization.
* **3.7** and the local laws use `assembleTwoPoint` with `uniformControl`. This works for the given auxiliary index type.
* **4.6** proves the ordered identities and both trace bounds separately. The main path reuses the existing coordinate contraction machinery and applies `covariancePair` for the diagonal and transpose error.
* **A.4** and the odd-cycle gain share `Cycle.parity`. **A.5** specializes `higherBound` to the moment and dual tests. The main argument takes the mixed-power estimate directly.
* **4.7** rotates the trace estimate from `momentCore`. **4.2** projects the uniform law from `twoEvent`. **4.3** projects the mean estimate from `meanStrip`. The proof of 5.2 uses that strip with its extra stability data.
* **5.1** includes `windowError_eq_sum`, which is the identity needed for 5.2. The full statement also handles arbitrary regularized observables.

## Reading assumptions and scope

* For 3.11(b), the incidence proof and determinant reduction replace parts of the cited algebraic argument. The invariant subspace and its dual suffice for 3.12. See [GenericAtoms.md](../blueprint/GenericAtoms.md).
* For A.1, use both the replacement estimate and the integrated remainder. The derivative calculus treats real and imaginary directions as two real coordinates at the same entry. For 4.8, `regularGramLaw` applies `regularHS` using the joint event from 4.2.
* For 6.2, a particle-generated function is represented by its anchored counting state. The stronger pointwise criterion requires all moments at i. The compact-uniform version with the intensity conclusion is `characterizationWithIntensity`. The limit is the pinned Gaussian β counting law. The intensity proof uses stationarity and the mean of the Poisson kernel.
* The two physical input classes are β = 1 and 2. The β = 1 hypothesis is reality of the polynomial. Compression justifies the transpose calculation with a possibly complex pencil. No extra reality hypothesis on its coefficients is required.

## Complete dependency table

For each proof the final column gives its nearest prerequisites among the audited names. This is the transitive reduction of the recorded reachability relation. A dash means the proof uses no other selected name. Follow the type links for the actual Lean hypotheses.

| Declaration | Project closure | Nearest audited prerequisites |
|---|---:|---|
| [`levelInvariant`](Types.txt#L1) | 63 | — |
| [`noCommonKernel`](Types.txt#L8) | 95 | — |
| [`minimalExists`](Types.txt#L12) | 413 | `polynomialCertificate` |
| [`schurIdentities`](Types.txt#L14) | 157 | — |
| [`physicalMDE`](Types.txt#L22) | 320 | — |
| [`boundaryValues`](Types.txt#L31) | 125 | — |
| [`twoPoint`](Types.txt#L47) | 502 | `assembleTwoPoint`, `uniformControl` |
| [`genericR`](Types.txt#L52) | 533 | — |
| [`irreducibleS`](Types.txt#L55) | 468 | `physicalMDE` |
| [`detIdentity`](Types.txt#L64) | 113 | — |
| [`freeBertini`](Types.txt#L70) | 370 | — |
| [`genericAtoms`](Types.txt#L73) | 384 | `Incidence.divisorAnalysis`, `Incidence.pathDichotomy`, `allSizeNilpotence` |
| [`allSizeNilpotence`](Types.txt#L75) | 12 | — |
| [`normalizedIrreducible`](Types.txt#L78) | 486 | `genericAtoms`, `genericDetIdentity`, `noCommonKernel` |
| [`genericRS`](Types.txt#L80) | 1,471 | `freeBertini`, `genericR`, `irreducibleS`, `normalizedIrreducible` |
| [`oneLaw`](Types.txt#L89) | 2,308 | — |
| [`defectIdentities`](Types.txt#L96) | 39 | — |
| [`priorBounds`](Types.txt#L109) | 2,725 | `oneLaw`, `schurIdentities`, `signedStripBound` |
| [`covarianceIdentities`](Types.txt#L135) | 30 | `gueContraction`, `orderedTracePair`, `transposeContraction` |
| [`chainBounds`](Types.txt#L159) | 62 | — |
| [`derivativeCuts`](Types.txt#L165) | 330 | `chainBounds` |
| [`productParity`](Types.txt#L196) | 30 | `Cycle.parity` |
| [`entryRemainder`](Types.txt#L202) | 3,389 | `derivativeCuts`, `directions`, `priorBounds`, `replacementDisk` |
| [`higherCumulants`](Types.txt#L225) | 3,277 | `higherBound` |
| [`fluctuationMoment`](Types.txt#L267) | 3,702 | `momentCore` |
| [`twoLaw`](Types.txt#L293) | 4,030 | `twoEvent` |
| [`regularHS`](Types.txt#L301) | 267 | `schurIdentities` |
| [`regularMean`](Types.txt#L317) | 4,094 | `meanStrip` |
| [`regularCoordinates`](Types.txt#L327) | 37 | `windowError_eq_sum` |
| [`globalOverlaps`](Types.txt#L342) | 84 | — |
| [`weakQUE`](Types.txt#L351) | 4,189 | `windowMean` |
| [`microBounds`](Types.txt#L364) | 2,928 | `oneLaw`, `schurIdentities`, `signedStripBound` |
| [`schwingerDyson`](Types.txt#L390) | 3,759 | `microBounds`, `projectedSymmetry` |
| [`profile`](Types.txt#L404) | 3,028 | `globalOverlaps`, `microBounds` |
| [`quadraticReduction`](Types.txt#L424) | 3,061 | `Profiles.reduction`, `profile` |
| [`spectralCorrections`](Types.txt#L447) | 343 | `realCompression` |
| [`corrections`](Types.txt#L469) | 3,313 | `Micro.correction`, `basisWindow`, `quadraticReduction`, `spectralCorrections` |
| [`loopRate`](Types.txt#L494) | 5,155 | `gapMean`, `schwingerDyson` |
| [`characterization`](Types.txt#L503) | 2,366 | — |
| [`regularEnergy`](Types.txt#L508) | 7,612 | `characterization`, `loopRate`, `vanishing_of_rate` |
| [`bulk`](Types.txt#L518) | 8,860 | `genericRS`, `minimalExists`, `regularEnergy` |
| [`genericDetIdentity`](Types.txt#L533) | 116 | `detIdentity` |
| [`absoluteIrreducible`](Types.txt#L538) | 8 | — |
| [`polynomialCertificate`](Types.txt#L541) | 289 | — |
| [`Incidence.divisorAnalysis`](Types.txt#L559) | 75 | `absoluteIrreducible` |
| [`Incidence.pathDichotomy`](Types.txt#L574) | 43 | — |
| [`realCompression`](Types.txt#L579) | 73 | — |
| [`projectedSymmetry`](Types.txt#L587) | 170 | `realCompression` |
| [`characterizationUniform`](Types.txt#L597) | 2,369 | `characterization` |
| [`basisWindow`](Types.txt#L602) | 77 | `windowError_eq_sum` |
| [`vanishing_of_rate`](Types.txt#L610) | 78 | — |
| [`Micro.correction`](Types.txt#L616) | 221 | — |
| [`Profiles.reduction`](Types.txt#L631) | 358 | — |
| [`gapMean`](Types.txt#L640) | 4,798 | `corrections`, `weakQUE` |
| [`signedStripBound`](Types.txt#L653) | 16 | — |
| [`uniformControl`](Types.txt#L656) | 189 | — |
| [`assembleTwoPoint`](Types.txt#L661) | 128 | — |
| [`gueContraction`](Types.txt#L664) | 9 | — |
| [`transposeContraction`](Types.txt#L668) | 7 | — |
| [`orderedTracePair`](Types.txt#L672) | 23 | — |
| [`covariancePair`](Types.txt#L688) | 34 | — |
| [`Cycle.parity`](Types.txt#L695) | 21 | — |
| [`cycleGain`](Types.txt#L697) | 124 | `Cycle.parity`, `chainBounds` |
| [`higherBound`](Types.txt#L705) | 3,271 | `cycleGain`, `derivativeCuts`, `directions`, `oneLaw`, `schurIdentities`, `signedStripBound` |
| [`momentIdentity`](Types.txt#L733) | 3,681 | `covariancePair`, `entryRemainder`, `higherBound` |
| [`leadingMean`](Types.txt#L761) | 3,324 | `covariancePair`, `derivativeCuts`, `directions`, `oneLaw`, `schurIdentities`, `signedStripBound` |
| [`momentCore`](Types.txt#L789) | 3,698 | `leadingMean`, `momentIdentity` |
| [`sourceEvent`](Types.txt#L813) | 3,767 | `momentCore` |
| [`twoEvent`](Types.txt#L837) | 4,023 | `assembleTwoPoint`, `defectIdentities`, `sourceEvent`, `uniformControl` |
| [`meanStrip`](Types.txt#L848) | 4,092 | `regularHS`, `twoEvent` |
| [`windowError_eq_sum`](Types.txt#L858) | 14 | — |
| [`actualWindowError_le`](Types.txt#L863) | 121 | `windowError_eq_sum` |
| [`windowMean`](Types.txt#L876) | 4,187 | `actualWindowError_le`, `meanStrip` |
| [`Intensity.stationary`](Types.txt#L886) | 2,382 | `characterization` |
| [`Intensity.factorValue`](Types.txt#L889) | 2,415 | `Intensity.stationary` |
| [`sineMeanMeasure`](Types.txt#L891) | 2,416 | `Intensity.factorValue` |
| [`sineIntensity`](Types.txt#L893) | 2,417 | `sineMeanMeasure` |
| [`characterizationWithIntensity`](Types.txt#L897) | 2,421 | `characterizationUniform`, `sineIntensity` |
| [`physicalLoops`](Types.txt#L907) | 5,192 | `loopRate` |
| [`bulkWithIntensity`](Types.txt#L909) | 8,912 | `bulk`, `sineIntensity` |
| [`replacementDisk`](Types.txt#L929) | 331 | `schurIdentities` |
| [`radius_small`](Types.txt#L955) | 3 | — |
| [`directions`](Types.txt#L957) | 38 | — |
| [`physicalBoundary`](Types.txt#L967) | 437 | `boundaryValues`, `physicalMDE` |
| [`regularGramLaw`](Types.txt#L992) | 4,057 | `regularHS`, `twoEvent` |
