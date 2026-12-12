/-
Non-vacuity check used by verify.sh (step 8).  Not part of the library; prepended to a generated file.

For a proposition `P` whose definition unfolds to `∀ x₁ … xₙ, C` (`C` not itself a `∀`/`→`):
  `nonvacuous% P`     is the type `Nonempty (Σ' x₁ … xₙ, True)`  — "all the binders and hypotheses of
                       `P` can be satisfied at the same time".  A proof of it is a witness.
  `#needs_witness P`  prints `NEEDS-WITNESS P` if one of the `xᵢ` is a proof (its type is a `Prop`),
                       and `NO-HYPOTHESIS P` otherwise.
The conclusion `C` is not looked at.
-/
open Lean Meta Elab Term Command

private def telescopeOf (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let fn := e.getAppFn
  unless fn.isConst do throwError "nonvacuous: expected a named proposition, got{indentExpr e}"
  let some e' ← delta? e | throwError "nonvacuous: cannot unfold{indentExpr e}"
  return e'.headBeta

elab "nonvacuous% " p:term : term => do
  let e ← elabTerm p none
  let body ← telescopeOf e
  forallTelescope body fun xs _ => do
    if xs.isEmpty then throwError "nonvacuous: {e} has no binders"
    let mut t : Expr := Lean.mkConst ``True
    for x in xs.reverse do
      let lam ← mkLambdaFVars #[x] t
      t ← mkAppM ``PSigma #[lam]
    mkAppM ``Nonempty #[t]

elab "#needs_witness " p:term : command => liftTermElabM do
  let e ← elabTerm p none
  let body ← telescopeOf e
  forallTelescope body fun xs _ => do
    let mut hyp := false
    for x in xs do
      if ← isProp (← inferType x) then hyp := true
    logInfo m!"{if hyp then "NEEDS-WITNESS" else "NO-HYPOTHESIS"} {p}"
