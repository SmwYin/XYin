/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Integer coefficients of Δ and q·j

Divisor sums, convolutions and power-series inversion compute the coefficients in integer
arrays. The definitions reduce in the kernel. `Soundness` identifies the resulting formal
series with the analytic expansions, and `Coeff` exposes the commands for computing them.
-/

namespace QExpansionTactic

/-- The `n`-th `q`-expansion coefficient of the normalized Eisenstein series
`E₄ = 1 + 240·∑ σ₃(n) qⁿ`. -/
def e4CoeffInt (n : Nat) : Int :=
  if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : Int)

/-- The `n`-th `q`-expansion coefficient of the normalized Eisenstein series
`E₆ = 1 - 504·∑ σ₅(n) qⁿ`. -/
def e6CoeffInt (n : Nat) : Int :=
  if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : Int)

/-- Evaluate a coefficient function on indices `0..n` into an array. -/
def coeffArray (f : Nat → Int) (n : Nat) : Array Int :=
  Array.ofFn fun i : Fin (n + 1) => f i

/-- Convolution coefficient `(a * b)_n = Σ_{i=0..n} a_i b_{n-i}`. -/
def convArrayCoeff (a b : Array Int) (n : Nat) : Int :=
  ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0

/-- Convolution table up to index `n`. -/
def convArrayUpTo (a b : Array Int) (n : Nat) : Array Int :=
  coeffArray (convArrayCoeff a b) n

/-- One step of the inversion loop of `inverseOnePlusCoeffsUpTo`: from the coefficients
`acc = [b₀, …, b_m]` of `(1 + a₁q + a₂q² + ⋯)⁻¹`, append `b_{m+1} = -Σ_{i=0..m} a_{i+1} b_{m-i}`
(and start with `b₀ = 1`). -/
def invStep (a acc : Array Int) : Nat → Array Int
  | 0 => acc.push 1
  | m + 1 => acc.push (-∑ i ∈ Finset.range (m + 1), a.getD (i + 1) 0 * acc.getD (m - i) 0)

/-- Coefficients of `(1 + a₁q + a₂q² + ...)⁻¹` up to index `n` (inclusive). -/
def inverseOnePlusCoeffsUpTo (a : Array Int) (n : Nat) : Array Int :=
  (List.range (n + 1)).foldl (invStep a) #[]

/-- The `q`-expansion coefficients of `Δ = (E₄³ - E₆²)/1728` up to index `n`
(the Ramanujan `τ` values `τ(0) = 0, τ(1) = 1, τ(2) = -24, …`).  The integer division
by `1728` is exact by the classical congruence `E₄³ ≡ E₆² [MOD 1728]`. -/
def deltaCoeffsArrayUpTo (n : Nat) : Array Int :=
  let e4 := coeffArray e4CoeffInt n
  let e6 := coeffArray e6CoeffInt n
  let e4Sq := convArrayUpTo e4 e4 n
  let e4Cube := convArrayUpTo e4Sq e4 n
  let e6Sq := convArrayUpTo e6 e6 n
  coeffArray (fun i => (e4Cube.getD i 0 - e6Sq.getD i 0) / 1728) n

/-- The `n`-th `q`-expansion coefficient of `Δ`, i.e. the Ramanujan `τ(n)`. -/
def deltaCoeffInt (n : Nat) : Int := (deltaCoeffsArrayUpTo n).getD n 0

/-- The list of `Δ`-coefficients `[τ(0), …, τ(n)]` (for `#qexp discriminant precision`). -/
def deltaCoeffsUpTo (n : Nat) : List Int := (deltaCoeffsArrayUpTo n).toList

/-- The `n`-th coefficient of the unit power series `Δ/q = 1 - 24q + 252q² - …`. -/
def deltaOverQCoeffInt (n : Nat) : Int := deltaCoeffInt (n + 1)

/-- The coefficients of `Δ/q` up to index `n`, as an array. -/
def deltaOverQArrayUpTo (n : Nat) : Array Int :=
  let delta := deltaCoeffsArrayUpTo (n + 1)
  coeffArray (fun i => delta.getD (i + 1) 0) n

/-- The coefficients of `q/Δ = (Δ/q)⁻¹` up to index `n`. -/
def qoverDeltaCoeffsArrayUpTo (n : Nat) : Array Int :=
  inverseOnePlusCoeffsUpTo (deltaOverQArrayUpTo n) n

/-- The `n`-th coefficient of the power series `q/Δ`. -/
def qoverDeltaCoeffInt (n : Nat) : Int :=
  (qoverDeltaCoeffsArrayUpTo n).getD n 0

/-- The `q`-expansion coefficients of `q·j = E₄³·(q/Δ)` up to index `n`; entry `n` is
the `j`-invariant Fourier coefficient `c(n-1)`, so the array starts `1, 744, 196884, …`. -/
def qjCoeffsArrayUpTo (n : Nat) : Array Int :=
  let top := n + 1
  let e4 := coeffArray e4CoeffInt top
  let e4Sq := convArrayUpTo e4 e4 top
  let e4Cube := convArrayUpTo e4Sq e4 top
  convArrayUpTo e4Cube (qoverDeltaCoeffsArrayUpTo n) n

/-- The `n`-th coefficient of `q·j`, i.e. the `j`-invariant coefficient `c(n-1)`. -/
def qjCoeffInt (n : Nat) : Int := (qjCoeffsArrayUpTo n).getD n 0

/-- The list of `q·j` coefficients `[1, 744, 196884, …]` (for `#qexp qj precision`). -/
def qjCoeffsUpTo (n : Nat) : List Int := (qjCoeffsArrayUpTo n).toList

/-- The formal power series `∑ qjCoeffInt(n)·qⁿ ∈ ℤ⟦q⟧`, the candidate `q`-expansion of
`q·j`; identified with the analytic expansion in `Soundness.lean`. -/
def qjQExpansion : PowerSeries ℤ :=
  PowerSeries.mk qjCoeffInt

/-- The `n`-th coefficient of `qjQExpansion` is the computed integer `qjCoeffInt n`. -/
theorem qjQExpansion_coeff_eq (n : Nat) :
    qjQExpansion.coeff n = qjCoeffInt n :=
  PowerSeries.coeff_mk n qjCoeffInt

/-- The formal power series `∑ τ(n)·qⁿ ∈ ℤ⟦q⟧`, the candidate `q`-expansion of `Δ`;
identified with the analytic expansion in `Soundness.lean`. -/
def deltaQExpansion : PowerSeries ℤ :=
  PowerSeries.mk deltaCoeffInt

/-- The `n`-th coefficient of `deltaQExpansion` is the computed `deltaCoeffInt n`. -/
theorem deltaQExpansion_coeff_eq (n : Nat) :
    deltaQExpansion.coeff n = deltaCoeffInt n :=
  PowerSeries.coeff_mk n deltaCoeffInt

end QExpansionTactic
