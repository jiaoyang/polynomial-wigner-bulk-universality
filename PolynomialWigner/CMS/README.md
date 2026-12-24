# CMS identities used by the target-property proofs

The shared CMS definitions and analytic basis theorems are imported from the
pinned `bourgade_huang` dependency through `PolynomialWigner.LoopEquations`.
The dependency is
[Loop-Equations-Characterize-Random-Matrix-Statistics-Lean](https://github.com/jiaoyang/Loop-Equations-Characterize-Random-Matrix-Statistics-Lean),
commit `e7643d52845c8d6c0564ee7f326dd578a68cd208`, using Lean 4.19.0 and mathlib
v4.19.0. The compatibility exports refer to the upstream declarations; they do
not define a second point-process model or introduce additional axioms.

The loop-equation characterization used for the polynomial-Wigner limit is
specialized from the upstream rational-beta theorem, at beta 1 and beta 2.
`PolynomialWigner.LoopEquationsCharacterization` records that adapter, and the
local law-uniqueness compatibility theorems use the imported uniqueness result.

The remaining files in this directory concern supplementary explicit CMS
identities. The coordinate-polynomial and equal-height calculations support
explicit characteristic-ratio formulas. The constant-sign calculation supports
the orthogonal one-ratio formula. These feed the local proofs of target
intensity and simplicity and, in the unitary case, the literal sine-kernel
factorial-density formula. They are retained for those conclusions, rather
than used as an independent replacement for the imported characterization.

At the source level, representative downstream paths are:

- `OrthogonalOneRatioFormula` to `OrthogonalHierarchyIntensity` and the
  orthogonal target-property modules.
- `OneRatioFormula`, `TwoRatioDeterminant` and `UniversalRatioDeterminant` to
  unitary target properties and `SineFactorialDensity`.

The current 30 October manuscript does not require an explicit orthogonal
Pfaffian formula. The unitary sine-kernel identification is an additional
endpoint; the main two-class universality result states convergence to the
Gaussian scaling-limit Sine laws.

Historically, this project contained a local copy of the deterministic CMS
formalization, originating in the 14 October `beta2-cms-lean-checkpoint.zip`.
That provenance does not describe the current dependency boundary: shared
proofs now come from the pinned repository. See the root `COVERAGE.md` for the
current manuscript correspondence and the limits of the semantic review.
