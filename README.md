# XYin

This repository is based on Chris Birkbeck's modular forms repository and is used for my PhD project on formalising modular curves in Lean.

## Current progress

The main completed components so far are:

1. Generalising the current `qExpansion` API in mathlib from modular forms to functions on the upper half plane that are periodic, holomorphic, and bounded at infinity.
2. Proving that the modular discriminant Delta and the j-function have integral q-expansion coefficients, and computing their first few coefficients explicitly.

## Shared foundations and builds

[ForMathlib](XYin/ForMathlib) provides the shared q-expansion and Laurent series APIs,
power series with coefficients in a base ring, the j-invariant, and Hermite normal form.
Import these modules directly when extending them in [PhD](XYin/PhD).
The [project overview](PROJECT_OVERVIEW.md#build-reachability) lists the additional lemmas
and their locations.

Run `lake build` to check the main library, including ForMathlib, and the test suite.
The Cox 11.1 development has a separate entry point.

```sh
lake build XYin.PhD.Cox.Theorem11_1.Main
```

To include both standalone research modules in the same build, run

```sh
lake build XYin XYinTest XYin.PhD.Cox.Theorem11_1.Main \
  XYin.PhD.Cox.Theorem11_1.ClassFieldLocalRadicalGenerator XYin.PhD.jFunction.qexp_junk_values
```
