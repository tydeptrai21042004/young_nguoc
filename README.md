# A Geometric Approach to the Reverse Young Inequality for Discrete Convolution

Lean 4 formalization accompanying the manuscript *A Geometric Approach to the Reverse Young Inequality for Discrete Convolution* by Tran Kim Huong.

The project develops a quantitative geometric principle for reflection-coupled operators on countable spaces with an involution and applies it to reverse Young inequalities for reflection mixing and discrete $h$-Hartley convolution. The formalization uses Mathlib and covers the principal results of the manuscript, including sharpness arguments and certified strict numerical inequalities.

## Mathematical contributions

- A geometric remainder inequality for $U=P_{\mathrm e}B+P_{\mathrm o}A$, under the energy condition $\|A\|_2\leq\lambda\|B\|_2$.
- Sharpness of the energy threshold $\lambda=\sqrt{2}$ for the existence of a positive remainder coefficient.
- Reverse Young constants for reflection mixing, including exact constants in the convex regime and at the nonconvex endpoints, and two-sided bounds in the nonconvex interior.
- Reverse Young inequalities with a remainder for discrete $h$-Hartley convolution, including explicit upper bounds below one for suitable exponents.
- A parametrization of one-sided cancellation chains, a sharp quasi-norm deficit inequality, and geometric witness families.

The classical discrete reverse Young inequality is also proved directly in Lean as a supporting result.

## Verification status

**Passed on 1 December 2026**, according to the recorded Colab verification run.

| Item | Result |
|---|---|
| Verified source revision | [`cd41da67`](https://github.com/tydeptrai21042004/young_nguoc/tree/cd41da67e47c8e6edd6ecd1dd40adb0752d88358) |
| Lean | 4.24.0 |
| Mathlib | v4.24.0 (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) |
| Lean source files | 42 |
| Lean source lines | 5,201 |
| Tracked manuscript statement checks | 36/36 passed |
| Named theorem and lemma dependency audits | 216/216 passed |
| Strict build and audit | Passed |
| Compilation errors / failed modules | 0 / 0 |
| Unconfirmed modules | 0 |
| Unexpected axiom dependencies | 0 |
| Reported warnings | 106 |

The recorded run reused an existing Lean toolchain, Mathlib installation and build cache. It completed the root build and the dependency audit successfully; it was not a clean rebuild of all dependencies.

The root file `ReverseYoung.lean` imports the mathematical modules and checks each tracked manuscript proposition against its proof declaration. `Tests/AxiomAudit.lean` reports transitive axiom dependencies, and `build.sh` checks the audit inventory and rejects unexpected dependencies. The permitted standard axioms are `propext`, `Classical.choice`, and `Quot.sound`. The strict script also rejects explicit proof-bypass tokens in the project library sources.

## Reproduce the verification

Requirements: Git, Bash, curl, Python 3, and internet access for the initial Lean and Mathlib installation. The Lean and Mathlib versions are specified in `lean-toolchain` and `lakefile.toml`.

Clone the repository and check out the verified revision:

```bash
git clone https://github.com/tydeptrai21042004/young_nguoc.git
cd young_nguoc
git checkout cd41da67e47c8e6edd6ecd1dd40adb0752d88358
bash build.sh --setup
```

For subsequent runs with the dependencies installed:

```bash
bash build.sh
```

The strict verification script builds the root module, checks the proof inventory, and audits all 216 named declarations. A successful run ends with:

```text
Build and dependency audit passed for 216 named declarations.
The 36 tracked statement checks are included in the root build.
```

For compilation alone, after setup:

```bash
lake build
```

For the raw axiom dependency reports:

```bash
lake env lean Tests/AxiomAudit.lean
```

The source distribution does not bundle Lean or Mathlib and is not an offline installation. The recorded Mathlib commit above identifies the dependency used in the successful run.

## Repository structure

| Path | Contents |
|---|---|
| `ReverseYoung/Foundations/` | Sequence spaces, extended energies, involutions, square summability |
| `ReverseYoung/Geometry/` | Scalar inequalities, energy compatibility, remainder and sharpness |
| `ReverseYoung/Convolution/` | Ordinary convolution, reverse Young, transfer, optimal constants, reflection mixing, normalized kernels |
| `ReverseYoung/Hartley/` | Weighted scaling, autocorrelation, cancellation chains, upper bounds, numerical certificates, asymptotics |
| `ReverseYoung/Statements/` | Independently stated mathematical targets |
| `ReverseYoung.lean` | Root module and 36 statement checks |
| `Tests/AxiomAudit.lean` | Transitive axiom dependency audit |
| `build.sh` | Setup, build and strict verification |
| `lean-toolchain`, `lakefile.toml` | Lean toolchain and Mathlib dependency configuration |

## Correspondence with the manuscript

| Manuscript result | Main proof module(s), relative to `ReverseYoung/` |
|---|---|
| Lemma 2.1: scalar inequalities, equality and sharpness | `Geometry/ScalarCancellation`, `ScalarEquality`, `ScalarInequalities`, `Balance`, `SecondOrder` |
| Proposition 2.2: energy compatibility | `Geometry/Compatibility` |
| Theorem 2.3 and Proposition 2.4: remainder and sharp threshold | `Geometry/Remainder`, `SharpThreshold` |
| Ordinary reverse Young, mass identity and Corollary 3.1 | `Convolution/ReverseYoungProof`, `Mass`, `Transfer` |
| Lemma 3.2 and Theorem 3.3: pair and mixing constants | `Convolution/PairOptimal`, `Optimality`, `NonconvexMixing` |
| Remark 3.4 and Corollary 3.5 | `Convolution/Optimality`, `Kernel` |
| Weighted Hartley normalization and autocorrelation | `Hartley/Scaling`, `WeightedWitness`, `Autocorrelation` |
| Corollary 4.1 and global bounds | `Hartley/MainRemainder` |
| Four-point and near-endpoint bounds | `Hartley/DeltaWitnesses`, `WeightedWitness`, `NearEndpoint` |
| Propositions 4.2 and 4.3: cancellation chains and sharp deficit | `Hartley/CancellationChain`, `ChainRecurrence`, `ChainSeries`, `Deficit`, `GeometricWitness` |
| Example 4.4: geometric and boundary families, strict numerical bounds | `Hartley/GeometricWitness`, `WeightedWitness`, `BoundaryWitness`, `NumericalCertificates` |
| Remark 4.5: small-exponent limit and minimizer | `Hartley/Asymptotic`, `Deficit` |

## Scope of the formalization

The 36 statement checks cover the principal mathematical claims, including the infinite-dimensional remainder inequality in extended-valued form. The formalization treats the nonconvex reflection-mixing result in positive lattice dimension and permits the near-endpoint neighborhood to depend on the fixed witness parameter.

The numerical certificates prove the strict inequalities below one using exact rational parameters and rigorous power bounds. They do not certify the six-decimal rounding of the displayed approximations. The sharp energy threshold is established, but optimality of the explicit remainder coefficient is not claimed. The optimal Hartley constant is bounded rather than determined throughout the interior exponent region.
