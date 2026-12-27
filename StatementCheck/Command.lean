import StatementCheck.Align

/-!
# `#check_statement`

`#check_statement C against thm` judges the proposition `C` against the statement of the theorem `thm`.
-/

open Lean Meta Elab Command Term

namespace StatementCheck

/-- What the judge concluded, in words. -/
def explain (verdict cause : String) : String :=
  match verdict with
  | "level0" => "ACCEPTED (level 0): the same statement once project definitions are unfolded."
  | "level1" => "ACCEPTED (level 1): equivalent by propositional and quantifier logic, whatever its content means."
  | "level2" => "ACCEPTED (level 2): equivalent by logic and equality, whatever its content means."
  | "refuted" => "WRONG: Lean proves the candidate false, and the reference is a theorem."
  | "separated" => "NOT ACCEPTED: a kernel-checked countermodel shows logic and equality alone cannot make it \
      equivalent. It could still be equivalent because of what its content means."
  | _ => s!"NO VERDICT: neither accepted nor shown different ({cause}). This does not mean the candidate is wrong."

/-- Elaborate `C` as a closed proposition: errors are thrown, never recovered into `sorry`. -/
def elabCandidate (stx : Syntax) : TermElabM Expr :=
  withOptions (fun o => (o.setBool `autoImplicit false).setBool `relaxedAutoImplicit false) <|
    Term.withoutErrToSorry do
      let e ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars e))
      if e.hasMVar then throwErrorAt stx "the candidate has unassigned metavariables"
      if e.hasSorry then throwErrorAt stx "the candidate contains `sorry`"
      unless ← wellTypedProp e do throwErrorAt stx "the candidate is not a proposition"
      return e

/-- Judge `C` against the statement `R` of a theorem: `(verdict, cause)`. -/
def checkStatement (C R : Expr) : MetaM (String × String) := do
  let (R, _, _) ← normChecked R
  let (C, _, _) ← normChecked (alignUniverses C R)
  let some nfR ← canon (isProjectDef (← getEnv)) R | return ("undetermined", "budget")
  let mut rl : Array RefLevel := #[]
  for lvl in [1, 2] do rl := rl.push ((← refLevel lvl nfR).getD default)
  rl ← addPass2 R rl
  let (_, row) ← judgeCore "F" "" "" C R nfR rl
  let get (k : String) : String := ((row.lookup k).bind (·.getStr?.toOption)).getD ""
  return (get "verdict", get "cause")

/-- `#check_statement C against thm`: does the proposition `C` say what the theorem `thm` says? -/
elab tk:"#check_statement " c:term " against " r:ident : command => do
  let saved ← getEnv
  let (verdict, cause) ← liftTermElabM do
    let nm ← realizeGlobalConstNoOverloadWithInfo r
    let some (.thmInfo ti) := (← getEnv).find? nm | throwErrorAt r "`{nm}` is not a theorem"
    let C ← elabCandidate c
    withRestoredMessages (checkStatement C ti.type)
  setEnv saved
  logInfoAt tk (explain verdict cause)

end StatementCheck
