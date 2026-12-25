# Bulk universality for polynomials of Wigner matrices

Lean 4 formalization of the article by Alice Guionnet, Jiaoyang Huang and Xiaoyu Wang.

[Article PDF](paper/polynomial_wigner_universality.pdf) · [Article and Lean dependency diagrams](paper/Proof-dependencies.pdf) · [arXiv v1](https://arxiv.org/html/2612.10014v1)

## Main result

[Theorem 1.4](PolynomialWigner_Paper/Universality.lean#L43) proves convergence of the rescaled eigenvalue process to the Sine β law. A single finite exceptional set depends only on the noncomposite self-adjoint polynomial. The result covers the real symmetric and complex Hermitian cases, with real polynomial coefficients required in the real case.

The combined theorem [`PolynomialWigner.Paper45.bulkWithIntensity`](PolynomialWigner_Paper/Paper.lean#L17) gives the scale $N\pi\rho(E)$ and proves that the limiting expected count on $[a,b]$ is $(b-a)/\pi$.

## Read the proof

The [diagram PDF](paper/Proof-dependencies.pdf) compares the article’s arguments with dependencies in the Lean proofs. Pages 1–4 trace the main steps. Page 5 explains which statements have separate proofs. Page 6 maps all 39 numbered results to 41 Lean declarations, including the three parts of Theorem 3.11.

[PolynomialWigner_Paper](PolynomialWigner_Paper.lean) imports the paper proofs. [PolynomialWigner](PolynomialWigner.lean) collects the supporting results. The characterization of the limiting law uses the [Bourgade–Huang formalization](https://github.com/jiaoyang/Loop-Equations-Characterize-Random-Matrix-Statistics-Lean/tree/e7643d52845c8d6c0564ee7f326dd578a68cd208).

## Build

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The [toolchain](lean-toolchain) pins Lean 4.19.0 and the [manifest](lake-manifest.json) pins the dependencies. The first command downloads the mathlib cache. Lake stores dependencies and build products in the ignored `.lake/` directory.

[Paper.lean](PolynomialWigner_Paper/Paper.lean#L38) prints the axioms of the combined theorem during the build. They are `propext`, `Classical.choice` and `Quot.sound`.
