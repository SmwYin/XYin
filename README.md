# XYin

XYin is a Lean formalisation of material from Cox, *Primes of the Form x² + ny²*,
and its analytic and algebraic prerequisites. The project grew out of Chris Birkbeck's
modular forms repository. The current focus is **Cox Theorem 11.1**.

## Start here

- [Theorem 11.1](XYin/PhD/Cox/Theorem11_1/Main.lean) proves integrality of the
  ideal j-value and identifies the field it generates over the imaginary quadratic
  field with the ring class field. The entry point remains
  `XYin.PhD.Cox.Theorem11_1.Main`.
- [Sections 11.B–C](XYin/PhD/Cox/Section11BC.lean) cover modular function fields,
  modular polynomials, lattices and singular moduli.
- [Meromorphy](XYin/PhD/Meromorphic/README.md) explains how to use the shared
  predicates. A [modular function](XYin/ForMathlib/NumberTheory/ModularFunctions/Basic.lean) satisfies
  `MMeromorphicNF ℂ`. Cox uses `MMeromorphic ℂ` for pointwise calculations such as
  [interpolation](XYin/PhD/Cox/ModularPolynomial/Interpolation.lean).
  The [modular function field](XYin/ForMathlib/NumberTheory/ModularFunctions/Algebra.lean)
  and [j as a modular function](XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/ModularFunction.lean)
  can both be imported without Cox. The field instance requires `Γ.HasDetPlusMinusOne`.
  A parabolic element supplies a positive period even when the group is nondiscrete.
  `ModularFunction.div_apply_of_ne_zero` evaluates the quotient of normal representatives
  whenever the denominator has nonzero value.
- [CuspFunction](XYin/ForMathlib/NumberTheory/ModularForms/QExpansion/CuspFunction.lean)
  covers local changes of q-parameter, limits at the cusp and inversion at nonzero cusp values.
  Its `UpperHalfPlane.cuspMeromorphicSubalgebra h` is the domain of the
  [Laurent expansion homomorphism](XYin/ForMathlib/NumberTheory/ModularFunctions/LaurentQExpansion/Algebra.lean)
  `UpperHalfPlane.laurentqExpansionAlgHom h`. Laurent expansion also preserves reciprocals,
  quotients and integral powers, including for the zero germ.
  [Integral descent](XYin/PhD/Cox/ModularPolynomial/IntegralDescent.lean) uses this map to
  compare coefficients of the analytic and formal Cox products in every degree.
- [The integral Laurent series of j](XYin/ForMathlib/NumberTheory/ModularFunctions/JFunction/QExpansion.lean)
  is `integralJ`. [Cox matrices](XYin/PhD/Cox/CoxMatrices/LaurentExpansion.lean)
  change its coefficient ring and reindex its exponents to obtain the expansion at width `m`.
  [Elliptic points](XYin/ForMathlib/NumberTheory/ModularForms/EllipticPoints.lean) treats
  vanishing and signed orders under a single slash transformation.
- [Coefficients](XYin/ForMathlib/NumberTheory/ModularForms/QExpansion/Coefficients.lean)
  provides the linear q-expansion map and coefficient submodules. For power series alone,
  import [HasCoeffsIn](XYin/ForMathlib/RingTheory/PowerSeries/HasCoeffsIn.lean).
  The predicate `PowerSeries.HasCoeffsIn R A f` supports operations such as `hf.mul hg`.
  Integer lifts exist over any target ring when the coefficients are integer images.
  The [lemmas on multiplicative maps](XYin/ForMathlib/Algebra/Group/Hom.lean)
  give divisibility criteria for coefficient lifts and an integer power criterion
  for Laurent expansions.
- The [Dashboard](progress/index.html) shows the import graph, alternative implementations
  and historical records. See the [Dashboard guide](progress/README.md) to refresh it.
  The [declaration ledger](progress/forMathlib-review.tsv) tracks the decisions and
  replacement APIs from stages 1–5 of the ForMathlib review.

## Build

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake build
lake --wfail build XYin.ForMathlib
lake build XYin.PhD.Cox.Theorem11_1.Main
```

The first command builds the main library and tests, including Theorem 11.1.
The second treats warnings in the shared build as errors. The third targets the theorem
directly. To inspect its axiom dependencies, run

```sh
lake env lean --stdin <<'LEAN'
import XYin.PhD.Cox.Theorem11_1.Main
#print axioms Cox.theorem_11_1_i
#print axioms Cox.theorem_11_1_ii
LEAN
```

Two independent targets complete the source tree for the XYin toolchain.

```sh
lake build XYin.PhD.Cox.Theorem11_1.Integrality XYin.PhD.ModularCurves
```

[Integrality](XYin/PhD/Cox/Theorem11_1/Integrality.lean) retains the unfinished
nonsquare-norm argument from the book. Its eleven deferred statements use `sorry`.
The main proof uses integrality of singular moduli. The [modular curves project](XYin/PhD/ModularCurves/README.md)
has a separate build, including instructions for its external AINTLIB sources.

## Source layout

| Directory | Contents |
| --- | --- |
| [ForMathlib](XYin/ForMathlib) | [Meromorphy in one local coordinate](XYin/ForMathlib/Geometry/Manifold/Meromorphic), its [upper half-plane specialisation](XYin/ForMathlib/Analysis/Complex/UpperHalfPlane/Meromorphic.lean), q-expansions, Laurent series, modular functions, the j-function, coefficient rings and linear algebra |
| [Cox](XYin/PhD/Cox) | Chapter 11 and the [Theorem 11.1 prerequisites](XYin/PhD/Cox/Theorem11_1/README.md) |
| [Meromorphic](XYin/PhD/Meromorphic) | Divisors of germs, alternative germ fields, local fractions, sheaf sections and comparisons |
| [ModularForms](XYin/PhD/ModularForms) | Modular forms, cusps, dimension formulas and the Sturm bound |
| [ModularFunctions](XYin/PhD/ModularFunctions) | Explicit j-coefficients and level transforms, alternate bundles, cusp coordinates and comparisons |
| [Analysis](XYin/PhD/Analysis), [PowerSeries](XYin/PhD/PowerSeries), [HermiteNormalForm](XYin/PhD/HermiteNormalForm) | Specialised extensions of the shared foundations |
| [Tactic/QExpansion](XYin/PhD/Tactic/QExpansion) | Computation, simplification and proofs about q-expansions |
| [XYinTest](XYinTest) | Examples, counterexamples and interface checks |
| [ModularCurves](XYin/PhD/ModularCurves) | Level-one geometry, projective line, modular-polynomial models and the separate AINTLIB bridge |

Use the smallest relevant module when extending the library. The [project overview](PROJECT_OVERVIEW.md#build-reachability)
lists current entry points alongside the earlier ForMathlib inventory.
