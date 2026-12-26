/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
import Lean
import Lean.Meta.Native
import Mathlib.Util.Qq
import XYin.PhD.Tactic.QExpansion.Compute

/-!
# Commands and proofs for coefficients of Δ and q·j

`#qexp` displays coefficients of the formal series defined in `Compute`. The term elaborator
`qexp_coeff` certifies individual coefficient identities using compiled native evaluation
and therefore depends on `Lean.ofReduceBool`. Enable `qexp.reportTiming` to log elapsed time.
-/

open scoped Qq

namespace QExpansionTactic

/-- Whether the `#qexp` commands and the `qexp_coeff` elaborator log the elapsed wall-clock
time. -/
register_option qexp.reportTiming : Bool := {
  defValue := false
  descr := "log the elapsed wall-clock time of `#qexp` and `qexp_coeff`"
}

open Lean Meta in
/-- Produce a proof of the decidable proposition `p` by compiled native evaluation of its
`Decidable` instance (a programmatic `native_decide`).  The resulting proof depends on
the `Lean.ofReduceBool` axiom. -/
def mkNativeDecideProofFor (p : Expr) : MetaM Expr := do
  let d ← mkDecide p
  match (← nativeEqTrue `qexp_coeff d) with
  | .notTrue =>
      throwError "native_decide evaluated proposition as false{indentExpr p}"
  | .success prf =>
      let inst := d.appArg!
      return mkApp3 (mkConst ``of_decide_eq_true) p inst prf

open Lean in
/-- The data describing one target of the `#qexp`/`qexp_coeff` machinery: a formal power
series together with its computable coefficient function (as a value for evaluation and
as a name for proof construction) and the bridging coefficient lemma. -/
structure QexpTarget where
  /-- The formal power series whose coefficient identities are certified. -/
  series : Q(PowerSeries ℤ)
  /-- The name of the computable coefficient function (e.g. `qjCoeffInt`). -/
  coeffName : Name
  /-- The name of the lemma `series.coeff n = coeffName n`. -/
  coeffEqName : Name
  /-- The coefficient function itself, for evaluation inside the elaborators. -/
  coeffFn : Nat → Int
  /-- The coefficient list `[c(0), …, c(n)]`, for the `#qexp _ precision` command. -/
  coeffsUpTo : Nat → List Int

/-- The `qexp_coeff`/`#qexp` target data for `q·j`. -/
def qjTarget : QexpTarget where
  series := q(qjQExpansion)
  coeffName := ``qjCoeffInt
  coeffEqName := ``qjQExpansion_coeff_eq
  coeffFn := qjCoeffInt
  coeffsUpTo := qjCoeffsUpTo

/-- The `qexp_coeff`/`#qexp` target data for `Δ`. -/
def deltaTarget : QexpTarget where
  series := q(deltaQExpansion)
  coeffName := ``deltaCoeffInt
  coeffEqName := ``deltaQExpansion_coeff_eq
  coeffFn := deltaCoeffInt
  coeffsUpTo := deltaCoeffsUpTo

/-- Look up the target data for a `#qexp`/`qexp_coeff` identifier (`qj` or `discriminant`). -/
def qexpTarget? : Lean.Name → Option QexpTarget
  | `qj => some qjTarget
  | `discriminant => some deltaTarget
  | _ => none

open Lean Meta Qq in
/-- Build a proof term of `t.series.coeff n = xQ` by chaining the bridging lemma
`t.coeffEqName` with a native-evaluation certificate of `t.coeffName n = xQ`
(via `mkNativeDecideProofFor`).  Fails if `xQ` does not evaluate to the actual
coefficient; `xQ` may be any closed integer term, not only a literal. -/
def mkQexpCoeffProof (t : QexpTarget) (n : Nat) (xQ : Q(ℤ)) : MetaM Expr := do
  let nQ : Q(Nat) := Qq.mkNatLitQ n
  let propExpr ← mkEq (← mkAppM t.coeffName #[nQ]) xQ
  let hval ← mkNativeDecideProofFor propExpr
  let proof0 ← mkAppM t.coeffEqName #[nQ]
  let proofExpr ← mkAppM ``Eq.trans #[proof0, hval]
  let series : Q(PowerSeries ℤ) := t.series
  let target : Q(Prop) := q(($series).coeff $nQ = $xQ)
  mkExpectedTypeHint proofExpr target

/-- `#qexp qj coeff n` / `#qexp discriminant coeff n` prints a single `q`-expansion
coefficient (informational; produces no proof term). -/
syntax (name := qexpCoeffCmd) "#qexp" ident "coeff" num : command

/-- `#qexp qj precision n` / `#qexp discriminant precision n` prints all coefficients up to
index `n` (informational; produces no proof term). -/
syntax (name := qexpPrecisionCmd) "#qexp" ident "precision" num : command

open Lean Elab Command in
elab_rules : command
  | `(command| #qexp $which:ident coeff $n:num) => do
      let some t := qexpTarget? which.getId
        | throwErrorAt which "unknown q-expansion target; expected `qj` or `discriminant`"
      let t0 ← liftIO IO.monoMsNow
      logInfoAt n (toString (t.coeffFn n.getNat))
      let t1 ← liftIO IO.monoMsNow
      if qexp.reportTiming.get (← getOptions) then
        logInfoAt n m!"[qexp time: {t1 - t0}ms]"
  | `(command| #qexp $which:ident precision $n:num) => do
      let some t := qexpTarget? which.getId
        | throwErrorAt which "unknown q-expansion target; expected `qj` or `discriminant`"
      let t0 ← liftIO IO.monoMsNow
      logInfoAt n (toString (t.coeffsUpTo n.getNat))
      let t1 ← liftIO IO.monoMsNow
      if qexp.reportTiming.get (← getOptions) then
        logInfoAt n m!"[qexp time: {t1 - t0}ms]"

end QExpansionTactic

/-- `qexp_coeff qj n` / `qexp_coeff discriminant n`: a proof term of the coefficient identity
`qjQExpansion.coeff n = c` (resp. for `deltaQExpansion`), with the value `c` computed
automatically.  The proof depends on the `Lean.ofReduceBool` axiom. -/
syntax (name := qexpCoeffAuto) "qexp_coeff" ident num : term

/-- `qexp_coeff qj n x` / `qexp_coeff discriminant n x`: a proof term of
`qjQExpansion.coeff n = x` (resp. for `deltaQExpansion`) for a user-supplied value
`x`; elaboration fails if `x` is not the actual coefficient. -/
syntax (name := qexpCoeffManual) "qexp_coeff" ident num term : term

open Lean Elab Term QExpansionTactic in
elab_rules : term
  | `(qexp_coeff $which:ident $n:num) => do
      let some t := qexpTarget? which.getId
        | throwErrorAt which "unknown q-expansion target; expected `qj` or `discriminant`"
      let nVal := n.getNat
      let t0 ← IO.monoMsNow
      let xQ : Q(ℤ) := Qq.mkIntLitQ (t.coeffFn nVal)
      let proof ← Lean.Meta.liftMetaM <| mkQexpCoeffProof t nVal xQ
      let t1 ← IO.monoMsNow
      if qexp.reportTiming.get (← getOptions) then
        logInfoAt n m!"[qexp_coeff time: {t1 - t0}ms]"
      pure proof
  | `(qexp_coeff $which:ident $n:num $x:term) => do
      let some t := qexpTarget? which.getId
        | throwErrorAt which "unknown q-expansion target; expected `qj` or `discriminant`"
      let nVal := n.getNat
      let xExpr ← elabTermEnsuringType x q(ℤ)
      synthesizeSyntheticMVarsNoPostponing
      let xQ : Q(ℤ) ← instantiateMVars xExpr
      let t0 ← IO.monoMsNow
      let proof ← Lean.Meta.liftMetaM <| mkQexpCoeffProof t nVal xQ
      let t1 ← IO.monoMsNow
      if qexp.reportTiming.get (← getOptions) then
        logInfoAt n m!"[qexp_coeff time: {t1 - t0}ms]"
      pure proof
