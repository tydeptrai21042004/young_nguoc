# ReverseYoung — clean Lean source project

Formalization development for *A Geometric Approach to the Reverse Young Inequality for Discrete Convolution*.

## Build

Requirements: Lean 4 / Lake v4.24.0, Mathlib v4.24.0, Git, Bash, curl for initial setup, and Python 3 for the axiom audit. Internet access is needed for first-time dependency installation.

```sh
bash build.sh --setup
```

On subsequent runs:

```sh
bash build.sh
```

For compilation alone, after setup:

```sh
lake build
```

The root module imports every mathematical source (directly or transitively) and type-checks each of the 36 tracked manuscript propositions against its proof declaration. The optional strict build script additionally checks the transitive axiom dependencies of all 216 named proof declarations. It fails on build errors or unexpected axiom dependencies.

## Layout

- `ReverseYoung/Foundations/`: sequence spaces, extended energies, involutions, square summability.
- `ReverseYoung/Geometry/`: scalar inequalities, energy compatibility, remainder, sharpness.
- `ReverseYoung/Convolution/`: ordinary convolution, reverse Young, transfer, optimal constants, mixing, normalized kernel.
- `ReverseYoung/Hartley/`: weighted Hartley scaling, autocorrelation, cancellation chains, bounds, numerical certificates, asymptotics.
- `ReverseYoung/Statements/`: the 36 independently stated principal mathematical targets.
- `ReverseYoung.lean`: minimal root import graph and all 36 statement checks.
- `Tests/AxiomAudit.lean`: kernel dependency checks.

## Status and manuscript scope

This is a source-level repair against commit `b8d506005a701a9b069a8e1d3c6754b6e691d13d`, not a kernel-certified release. The latest supplied log confirms that WeightedWitness compiled; NonconvexMixing failed on three obligations in its two-point witness proof. The repair uses the original nonzero hypothesis and direct conditional simplification, preserving the proposition and witness. No theorem statements are removed or weakened. The audit now includes `ReverseYoung.quasiNorm_nonneg`, which was omitted from the 215-entry list.

All 40 mathematical modules are reachable from `ReverseYoung.lean`; the 36 statement checks and all 216 named theorem/lemma declarations remain in the project. The source inventory is distinct from successful compilation. A strict build must succeed, and all 216 dependency reports must contain only the permitted standard axioms, before describing these targets as verified. The archive does not contain Lean or Mathlib and is not an offline bundle.

### Manuscript mapping

| Manuscript result | Main proof module(s) |
|---|---|
| Lemma 2.1 (scalar inequalities, equality, sharpness) | Geometry/ScalarCancellation, ScalarEquality, ScalarInequalities, Balance, SecondOrder |
| Proposition 2.2 (compatibility) | Geometry/Compatibility |
| Theorem 2.3 and Proposition 2.4 (remainder and sharp threshold) | Geometry/Remainder, SharpThreshold |
| Ordinary reverse Young and mass; Corollary 3.1 | Convolution/ReverseYoungProof, Mass, Transfer |
| Lemma 3.2 and Theorem 3.3 (pair and mixing constants) | Convolution/PairOptimal, Optimality, NonconvexMixing |
| Remark 3.4; Corollary 3.5 | Convolution/Optimality, Kernel |
| Weighted Hartley definition and normalization; autocorrelation | Hartley/Scaling, WeightedWitness, Autocorrelation |
| Corollary 4.1 and global bounds | Hartley/MainRemainder |
| Four-point and near-endpoint bounds | Hartley/DeltaWitnesses, WeightedWitness, NearEndpoint |
| Propositions 4.2 and 4.3 (chain and sharp deficit) | Hartley/CancellationChain, ChainRecurrence, ChainSeries, Deficit, GeometricWitness |
| Example 4.4 (geometric and boundary families and numerical strict inequalities) | Hartley/GeometricWitness, WeightedWitness, BoundaryWitness, NumericalCertificates |
| Remark 4.5 (small-q limit and minimizer) | Hartley/Asymptotic, Deficit |

The 36 checks cover principal mathematical claims rather than every displayed equation or decimal rounding. In particular, numerical certificates prove strict bounds below one; they do not certify the printed six-place decimal approximations. The nonconvex mixing result uses positive lattice dimension, which should be explicit in the manuscript. The near-endpoint existence statement allows its neighborhood to depend on the fixed witness parameter t. The statement checks refer to actual theorem declarations, not replacement proofs or empirical tests.

### Existing Colab runtime

After applying the patch to GitHub, use a no-reinstallation runner with expected audit count 216 (not the old V11 runner with embedded older source hashes). Keep the existing `/content/young_nguoc/.lake` and Lean toolchain. Run `bash build.sh` with the existing toolchain on PATH. The strict script must fail if compilation or the dependency audit fails.
