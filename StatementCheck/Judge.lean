import StatementCheck.Project

/-!
# The judge

Decides whether a candidate statement `C` says the same thing as a reference theorem `R`.

* **Level 0:** `C` and `R` are identical once the project's own definitions are unfolded.
* **Level k (1, 2):** every subterm outside the logical vocabulary `L_k` is replaced by a variable (an *atom*), and
  `∀ atoms, C' ↔ R'` is proved. `L₁` is `∀ → ∧ ∨ ¬ ↔ ∃ True False`; `L₂` adds `=`. A kernel-checked countermodel to
  `∀ atoms, R'` is also required, so the equivalence cannot hold just because `R` is true.

Every acceptance, countermodel and refutation is a term checked by the Lean kernel, free of `sorry`, and using only the
standard axioms (`kernelAdd`).

The proof search is version 10 of the checker, extracted unchanged from its development file. Section numbers (`§36`)
in the comments refer to that project's registration log.
-/

open Lean Meta Elab Command Term

namespace StatementCheck

/-! ## §38 tactics -/

theorem faith_exists_ne' {α : Type*} [Nontrivial α] (a : α) : ∃ b, a ≠ b := (exists_ne a).imp fun _ h => h.symm

/-- The pool constants in context: both sides of every `a ≠ b` / `¬ a = b` hypothesis. -/
def poolConsts : MetaM (Array Expr) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    let ab? : Option (Expr × Expr) :=
      if t.isAppOfArity ``Ne 3 then some (t.getArg! 1, t.getArg! 2)
      else if t.isAppOfArity ``Not 1 && (t.getArg! 0).isAppOfArity ``Eq 3 then
        some ((t.getArg! 0).getArg! 1, (t.getArg! 0).getArg! 2)
      else none
    if let some (a, b) := ab? then
      for c in [a, b] do
        unless c.hasLooseBVars || out.contains c do out := out.push c
  return out

open Lean.Elab.Tactic in
/-- §38: refute `¬ P` by destructuring `P` and specializing every universal hypothesis at the pool constants. -/
elab "faith_pool" : tactic => do
  evalTactic (← `(tactic| (intro hfp; try (cases_type* Exists And))))
  let specialized ← withMainContext do
    let consts ← poolConsts
    let mut specialized : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      match (← instantiateMVars d.type).consumeMData with
      | .forallE _ T _ _ =>
        if ← isProp T then continue
        for c in consts do
          if ← isDefEq (← inferType c) T then
            let g ← getMainGoal
            let v := mkApp d.toExpr c
            let g' ← g.assert `hpc (← inferType v) v
            let (_, g'') ← g'.intro1P
            replaceMainGoal [g'']
            unless specialized.contains d.fvarId do specialized := specialized.push d.fvarId
      | _ => pure ()
    return specialized
  -- §38a: first with the specialized universal hypotheses cleared. Kept, `simp_all` can turn one into a looping
  -- rewrite (`∀ x, x = a` rewrites `a` to `a`); then as in §38
  let s ← saveState
  let ok ← tryCatchRuntimeEx (do
      liftMetaTactic fun g => do return [← g.tryClearMany specialized]
      evalTactic (← `(tactic| simp_all))
      pure (← getUnsolvedGoals).isEmpty)
    fun ex => if ex.isInterrupt || ex.isMaxHeartbeat then throw ex else pure false
  unless ok do
    s.restore
    evalTactic (← `(tactic| simp_all))

open Lean.Elab.Tactic in
/-- §38: prove a hypothesis by a case split of its first bound variable against a pool constant. -/
elab "faith_cases" : tactic => do
  evalTactic (← `(tactic| intros))
  withMainContext do
    let consts ← poolConsts
    let mut split := false
    for d in (← getLCtx) do
      if split then break
      if d.isImplementationDetail then continue
      let T ← inferType d.toExpr
      if ← isProp T then continue
      if consts.contains d.toExpr then continue
      for c in consts do
        if ← isDefEq (← inferType c) T then
          let e ← mkEq d.toExpr c
          liftMetaTactic fun g => do
            let r ← g.byCases e
            pure [r.1.mvarId, r.2.mvarId]
          split := true
          break
  evalTactic (← `(tactic| all_goals (simp_all [exists_ne, faith_exists_ne'])))

/-! ## The checker -/

/-- Per-check heartbeat budget (prereg §8), in the units of the `maxHeartbeats` option. -/
def budget : Nat := 200000

/-- §38a: the cap of one phase-E tactic alternative (refutation; the §38/§38a hypothesis alternatives), each run
separately (`firstCapped`). Twice the largest successful single alternative measured on the smoke separations
(2.47·10⁶ heartbeats); failing alternatives there reached 132·10⁶. -/
def capE : Nat := budget / 40

/-- Is `n` under one of the project's namespaces (`#statement_project`)? -/
def inProject (env : Environment) (n : Name) : Bool :=
  (projectExt.getState env).any (·.isPrefixOf n)

/-- Project definitions: `defnInfo` constants under one of the project's namespaces. -/
def isProjectDef (env : Environment) (n : Name) : Bool :=
  inProject env n &&
    (match env.find? n with
     | some (.defnInfo _) => true
     | _ => false)

/-- Run `x` with a fresh heartbeat budget; `none` on any exception, including a heartbeat timeout. -/
def budgeted {α : Type} (x : MetaM α) : MetaM (Option α × String) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
    withCurrHeartbeats <|
      tryCatchRuntimeEx (do let r ← x; pure (some r, ""))
        (fun ex => do pure (none, String.ofList ((← ex.toMessageData.toString).toList.take 300)))

/-- `budgeted` with an explicit budget (§36: separation and refutation searches). -/
def budgetedN {α : Type} (n : Nat) (x : MetaM α) : MetaM (Option α × String) :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := n * 1000 }) <|
    withCurrHeartbeats <|
      tryCatchRuntimeEx (do let r ← x; pure (some r, ""))
        (fun ex => do pure (none, String.ofList ((← ex.toMessageData.toString).toList.take 300)))

/-- `Meta.isDefEq` at default transparency. -/
def metaDefEq (a b : Expr) : MetaM (Option Bool × String) :=
  budgeted (withTransparency .default (isDefEq a b))

/-- The kernel's definitional-equality check (run on Meta positives only). -/
def kernelDefEq (a b : Expr) : MetaM (Option Bool) := do
  match Kernel.isDefEq (← getEnv) {} a b with
  | .ok r => pure (some r)
  | .error _ => pure none

/-- Is `e` a well-typed proposition? -/
def wellTypedProp (e : Expr) : MetaM Bool := do
  try
    check e
    isProp e
  catch _ => pure false

/-! ## Output -/

/-- One output row, appended to the file named by `STATEMENT_CHECK_OUT` and flushed at once, so a killed command keeps
the rows it produced. Without that variable, nothing is written. -/
def emit (j : Json) : IO Unit := do
  match ← IO.getEnv "STATEMENT_CHECK_OUT" with
  | some path =>
    IO.FS.withFile path .append fun h => do
      h.putStrLn j.compress
      h.flush
  | none => pure ()

/-- Run `x` and restore the message log afterwards, so errors a check logs (rather than throws) cannot accumulate
towards `maxErrors` and stop the run. -/
def withRestoredMessages {α : Type} (x : MetaM α) : MetaM α := do
  let msgs := (← getThe Core.State).messages
  let r ← x
  modifyThe Core.State fun st => { st with messages := msgs }
  pure r

def rowJ (set ref cand : String) (m : Option Bool) (k : Option Bool) (note : String) (ms : Nat)
    (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("set", toJson set), ("ref", toJson ref), ("cand", toJson cand), ("meta", toJson m),
    ("kernel", toJson k), ("note", toJson note), ("ms", toJson ms)] ++ extra)

/-- ζ-reduce every `let`/`have` (ζ is part of 𝒢₀'s definitional equality; `deltaExpand` only ζ-reduces at the
sites it unfolds, so a statement's own `have D' := …; …` survives it). -/
def zetaAll (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e => match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue)

/-- 𝒢₀'s canonical form, exactly as calibrated (`Gauge0.lean`): δ-unfold the project definitions, no ζ. -/
def canon0 (p : Name → Bool) (e : Expr) : MetaM (Option Expr) := do
  pure (← budgeted (deltaExpand e p)).1

/-- §32: strip every mdata node. -/
def stripMData (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e => match e with
    | .mdata _ b => return .visit b
    | _ => return .continue)

/-- §32: v8's level-0 canonical form. δ-unfold `p` and the reducible logical abbreviations `Ne`, `GT.gt`, `GE.ge`; ζ;
full β; no mdata. Compared syntactically, so matchers, recursors, numerals and decidability are never evaluated. -/
def canonL0 (p : Name → Bool) (e : Expr) : MetaM (Option Expr) := do
  pure (← budgeted (do
    let e ← deltaExpand e (fun n => p n || n == ``Ne || n == ``GT.gt || n == ``GE.ge)
    let e ← zetaAll e
    let e ← Core.betaReduce e
    stripMData e)).1

/-- §36 pass 2: δ-unfold `p` and `Ne`, `GT.gt`, `GE.ge`; ζ. Budgeted. -/
def canon2 (p : Name → Bool) (e : Expr) : MetaM (Option Expr) := do
  pure (← budgeted (do zetaAll (← deltaExpand e (fun n => p n || n == ``Ne || n == ``GT.gt || n == ``GE.ge)))).1

/-- Canonical form under `p` (δ-unfold the project definitions, then ζ-reduce), budgeted. -/
def canon (p : Name → Bool) (e : Expr) : MetaM (Option Expr) := do
  pure (← budgeted (do zetaAll (← deltaExpand e p))).1

/-! ## The checker (mode `check`, prereg §11)

**Abstraction.** `skel` walks a gauge-fixed statement along the skeleton rules and hands every content atom to
`onAtom`. Pass 1 records the atoms of C and R (closed over the bound variables they depend on, identified up to
α-equivalence); pass 2 replaces each by a fresh variable applied to those bound variables. -/

/-- The scope variables `e` depends on, closed through their types, in scope order; and `e` abstracted over them. -/
def closeOver (scope : Array Expr) (e : Expr) : MetaM (Array Expr × Expr) := do
  let mut deps : Array Expr := scope.filter fun x => e.containsFVar x.fvarId!
  let mut changed := true
  while changed do
    changed := false
    for x in scope do
      unless deps.contains x do
        let mut needed := false
        for d in deps do
          if (← inferType d).containsFVar x.fvarId! then needed := true
        if needed then
          deps := deps.push x
          changed := true
  let ordered := scope.filter (deps.contains ·)
  return (ordered, ← mkLambdaFVars ordered e)

partial def skel (lvl : Nat) (scope : Array Expr) (onAtom : Array Expr → Expr → MetaM Expr) (e : Expr) :
    MetaM Expr := do
  let e := e.consumeMData
  match e with
  | .forallE n t b bi =>
    let impl ← if b.hasLooseBVars then pure false else isProp t
    if impl then
      return .forallE n (← skel lvl scope onAtom t) (← skel lvl scope onAtom b) bi
    else
      withLocalDecl n bi t fun x => do
        mkForallFVars #[x] (← skel lvl (scope.push x) onAtom (b.instantiate1 x))
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      return mkApp2 e.getAppFn (← skel lvl scope onAtom (e.getArg! 0)) (← skel lvl scope onAtom (e.getArg! 1))
    if e.isAppOfArity ``Not 1 then
      return mkApp e.getAppFn (← skel lvl scope onAtom (e.getArg! 0))
    if e.isConstOf ``True || e.isConstOf ``False then return e
    if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam n t b bi =>
        let lam ← withLocalDecl n bi t fun x => do
          mkLambdaFVars #[x] (← skel lvl (scope.push x) onAtom (b.instantiate1 x))
        return mkApp2 e.getAppFn (e.getArg! 0) lam
      | _ => return ← onAtom scope e
    if lvl ≥ 2 && e.isAppOfArity ``Eq 3 then
      return mkApp3 e.getAppFn (e.getArg! 0) (← onAtom scope (e.getArg! 1)) (← onAtom scope (e.getArg! 2))
    onAtom scope e

/-- The atom table of some statements (pass 1). -/
def atomKeys (lvl : Nat) (es : Array Expr) : MetaM (Array Expr) := do
  let tab ← IO.mkRef (#[] : Array Expr)
  for e in es do
    discard <| skel lvl #[] (fun scope a => do
      let (_, key) ← closeOver scope a
      unless (← tab.get).any (· == key) do tab.modify (·.push key)
      pure a) e
  tab.get

/-- Pass 2, inside a context where `avs` are the atom variables of `keys`. -/
def generalise (lvl : Nat) (keys avs : Array Expr) (e : Expr) : MetaM Expr :=
  skel lvl #[] (fun scope a => do
    let (deps, key) ← closeOver scope a
    match keys.findIdx? (· == key) with
    | some i => pure (mkAppN avs[i]! deps)
    | none => throwError "faith1: an atom is missing from the table") e

/-- `∀ atoms, body(atoms)` for the given statements' joint atoms, and the keys (the original atoms, closed). -/
def schema (lvl : Nat) (es : Array Expr) (mk : Array Expr → MetaM Expr) : MetaM (Expr × Array Expr) := do
  let keys ← atomKeys lvl es
  let types ← keys.mapM inferType
  withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"atom{i}", t)) fun avs => do
    let gs ← es.mapM (generalise lvl keys avs)
    pure (← mkForallFVars avs (← mk gs), keys)

/-! ### §36 pass 2: the coarse schema (occurrence-order keys) -/

/-- Free variables in pre-order of first occurrence. -/
partial def occOrder (e : Expr) (acc : Array FVarId) : Array FVarId :=
  match e with
  | .fvar id => if acc.contains id then acc else acc.push id
  | .app f a => occOrder a (occOrder f acc)
  | .lam _ t b _ => occOrder b (occOrder t acc)
  | .forallE _ t b _ => occOrder b (occOrder t acc)
  | .letE _ t v b _ => occOrder b (occOrder v (occOrder t acc))
  | .mdata _ b => occOrder b acc
  | .proj _ _ b => occOrder b acc
  | _ => acc

/-- Move element `src` of `l` to position `dst` (`dst ≤ src`). -/
def moveBefore (l : List Expr) (src dst : Nat) : List Expr :=
  let x := l[src]!
  let l' := l.eraseIdx src
  l'.take dst ++ [x] ++ l'.drop dst

/-- §36: `closeOver` with the bound variables ordered by first occurrence in the atom (variables reached only
through types first), then repaired so that every variable's type mentions only earlier ones. -/
def closeOverOcc (scope : Array Expr) (e : Expr) : MetaM (Array Expr × Expr) := do
  let (deps, _) ← closeOver scope e
  let occ := (occOrder e #[]).filterMap fun id => deps.find? (·.fvarId! == id)
  let mut ord : List Expr := (deps.filter (fun d => !occ.contains d) ++ occ).toList
  let mut guard := 0
  let mut changed := true
  while changed && guard < 64 do
    changed := false
    guard := guard + 1
    let mut i := 0
    while i < ord.length do
      let ti ← inferType ord[i]!
      let later := ord.drop (i + 1)
      match later.findIdx? (fun d => ti.containsFVar d.fvarId!) with
      | some j =>
        ord := moveBefore ord (i + 1 + j) i
        changed := true
      | none => pure ()
      i := i + 1
  let ordA := ord.toArray
  return (ordA, ← mkLambdaFVars ordA e)

def atomKeys2 (lvl : Nat) (es : Array Expr) : MetaM (Array Expr) := do
  let tab ← IO.mkRef (#[] : Array Expr)
  for e in es do
    discard <| skel lvl #[] (fun scope a => do
      let (_, key) ← closeOverOcc scope a
      unless (← tab.get).any (· == key) do tab.modify (·.push key)
      pure a) e
  tab.get

def generalise2 (lvl : Nat) (keys avs : Array Expr) (e : Expr) : MetaM Expr :=
  skel lvl #[] (fun scope a => do
    let (deps, key) ← closeOverOcc scope a
    match keys.findIdx? (· == key) with
    | some i => pure (mkAppN avs[i]! deps)
    | none => throwError "faith10: an atom is missing from the pass-2 table") e

/-- §36: the pass-2 schema, `∀ atoms, body(atoms)` with occurrence-order keys. -/
def schema2 (lvl : Nat) (es : Array Expr) (mk : Array Expr → MetaM Expr) : MetaM (Expr × Array Expr) := do
  let keys ← atomKeys2 lvl es
  let types ← keys.mapM inferType
  withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"atom{i}", t)) fun avs => do
    let gs ← es.mapM (generalise2 lvl keys avs)
    pure (← mkForallFVars avs (← mk gs), keys)

/-! **Countermodel search** for `∀ atoms, R'`: constant assignments (Prop atoms True/False, polarity-guided first;
term atoms two distinct constants), kept leading binders instantiated, residue refuted by `simp_all`. -/

/-- Polarities of the atom occurrences of a schema body (`+1` conclusion side, `-1` antecedent side, `0` under ↔),
and the equations between term atoms with their polarity. -/
partial def polar (lvl : Nat) (avs : Array Expr) (pol : Int) (e : Expr)
    (props : IO.Ref (Array (Nat × Int))) (eqs : IO.Ref (Array (Nat × Nat × Int))) : MetaM Unit := do
  let e := e.consumeMData
  let idx (f : Expr) : Option Nat := avs.findIdx? (· == f)
  match e with
  | .forallE n t b bi =>
    let impl ← if b.hasLooseBVars then pure false else isProp t
    if impl then
      polar lvl avs (-pol) t props eqs
      polar lvl avs pol b props eqs
    else withLocalDecl n bi t fun x => polar lvl avs pol (b.instantiate1 x) props eqs
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      polar lvl avs pol (e.getArg! 0) props eqs
      polar lvl avs pol (e.getArg! 1) props eqs
    else if e.isAppOfArity ``Iff 2 then
      polar lvl avs 0 (e.getArg! 0) props eqs
      polar lvl avs 0 (e.getArg! 1) props eqs
    else if e.isAppOfArity ``Not 1 then polar lvl avs (-pol) (e.getArg! 0) props eqs
    else if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam n t b bi => withLocalDecl n bi t fun x => polar lvl avs pol (b.instantiate1 x) props eqs
      | _ => pure ()
    else if lvl ≥ 2 && e.isAppOfArity ``Eq 3 then
      match idx (e.getArg! 1).getAppFn, idx (e.getArg! 2).getAppFn with
      | some i, some j => eqs.modify (·.push (i, j, pol))
      | _, _ => pure ()
    else
      if let some i := idx e.getAppFn then props.modify (·.push (i, pol))

/-- Two distinct closed elements of `T` and the proof that they differ (`exists_pair_ne`, needs `Nontrivial T`). -/
def pairPool (T : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  try
    let ex ← mkAppOptM ``exists_pair_ne #[T, none]
    let a ← mkAppM ``Classical.choose #[ex]
    let spec ← mkAppM ``Classical.choose_spec #[ex]
    let b ← mkAppM ``Classical.choose #[spec]
    let hab ← mkAppM ``Classical.choose_spec #[spec]
    pure (some (a, b, hab))
  catch _ => pure none

/-- Run a tactic on a goal; the closed proof if it closes it. -/
def runTac (goal : Expr) (tac : TSyntax `tactic) : MetaM (Option Expr) :=
  withRestoredMessages <| Term.TermElabM.run' do
    let mv ← mkFreshExprMVar goal
    -- §38a: a tactic that hits the recursion limit fails like any other; `try … catch` rethrows it, which aborted
    -- the whole enclosing search. The heartbeat limit still propagates (it is the budget).
    tryCatchRuntimeEx (do
      let gs ← Lean.Elab.Tactic.run mv.mvarId! (Lean.Elab.Tactic.evalTactic tac)
      if gs.isEmpty then
        let pf ← instantiateMVars mv
        -- §21 D0: tactic error recovery can close a goal with `sorryAx`; such a term is not a proof
        return if pf.hasMVar || pf.hasSorry then none else some pf
      return none)
      fun ex => if ex.isInterrupt || ex.isMaxHeartbeat then throw ex else return none

/-- §38a: `runTac` under its own heartbeat cap (units of `maxHeartbeats`); reaching the cap is a failure. The cap
replaces the enclosing limit while it runs, so the enclosing budget can be overrun by at most `cap`. -/
def runTacCap (cap : Nat) (goal : Expr) (tac : TSyntax `tactic) : MetaM (Option Expr) := do
  return (← budgetedN cap (runTac goal tac)).1.join

/-- §38a: the alternatives of a `first` chain in order, each under its own cap. Inside one `first`, an alternative
that reaches a resource limit (a runtime error, which `first` does not catch) ends the whole chain, so the later
alternatives never run. -/
def firstCapped (cap : Nat) (goal : Expr) (alts : Array (TSyntax `tactic)) : MetaM (Option Expr) := do
  for alt in alts do
    if let some p ← runTacCap cap goal alt then return some p
  return none

/-- v3 phase B (§17 B1): the producer table, `(head constant, theorem, number of leading binders)` for every project
theorem whose conclusion's head is not logical vocabulary, fewest binders first. -/
abbrev Producers := Array (Name × Name × Nat)

def logicalHeads : List Name :=
  [``Eq, ``Iff, ``And, ``Or, ``Not, ``Exists, ``True, ``False, ``Ne, ``HEq]

def producerTable : MetaM Producers := do
  let env ← getEnv
  let out := env.constants.fold (init := (#[] : Producers)) fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      if inProject env n then
        match ci.type.getForallBody.getAppFn.constName? with
        | some h => if logicalHeads.contains h then acc else acc.push (h, n, ci.type.getForallBinderNames.length)
        | none => acc
      else acc
    | _ => acc
  return out.qsort fun a b => a.2.2 < b.2.2 || (a.2.2 == b.2.2 && Name.lt a.2.1 b.2.1)

/-- §21 D1: the data producers, `(head, definition, binders)` for every project definition whose result's head is a
structure (not a class), fewest binders first. -/
def dataProducerTable : MetaM Producers := do
  let env ← getEnv
  let out := env.constants.fold (init := (#[] : Producers)) fun acc n ci =>
    match ci with
    | .defnInfo _ =>
      if inProject env n then
        match ci.type.getForallBody.getAppFn.constName? with
        | some h => if isStructure env h && !isClass env h then acc.push (h, n, ci.type.getForallBinderNames.length)
                    else acc
        | none => acc
      else acc
    | _ => acc
  return out.qsort fun a b => a.2.2 < b.2.2 || (a.2.2 == b.2.2 && Name.lt a.2.1 b.2.1)

/-- v3 phase B: the search options. `none` is phase A (v2 exactly). `guarded` (v4 phase C, §19): every alternative
of a `first` combinator must close its goal. `lookahead` (v5 phase D, §21): data producers, lookahead, canonical
producer types (cached in `canonCache`). -/
structure PhaseB where
  producers : Producers
  guarded : Bool := false
  dataProducers : Producers := #[]
  lookahead : Bool := false
  canonCache : Option (IO.Ref (Array (Name × Expr))) := none
  eqAtoms : Bool := false
  /-- §38a: the current assignment's pool inequalities, for the last phase-E hypothesis alternative -/
  habs : Array Expr := #[]
  deriving Inhabited

/-- §21: a producer's type gauge-fixed like the reference (δ-unfold project definitions, ζ), cached. -/
def canonType (pb : PhaseB) (nm : Name) : MetaM (Option Expr) := do
  if let some ref := pb.canonCache then
    if let some (_, t) := (← ref.get).find? (·.1 == nm) then return some t
  let ci ← getConstInfo nm
  let some t ← canon (isProjectDef (← getEnv)) ci.type | return none
  if let some ref := pb.canonCache then ref.modify (·.push (nm, t))
  return some t

/-- The constant with fresh universe metavariables, and its canonical type at those universes. -/
def canonConst (pb : PhaseB) (nm : Name) : MetaM (Option (Expr × Expr)) := do
  let some t ← canonType pb nm | return none
  let ci ← getConstInfo nm
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  return some (mkConst nm us, t.instantiateLevelParams ci.levelParams us)

/-- The kept-hypothesis tactic: v2's, or guarded (§19). -/
def hypTac (pb : Option PhaseB) : MetaM (TSyntax `tactic) :=
  if pb.any (·.guarded) then
    `(tactic| first | (trivial; done) | (simp; done) | (rfl; done) | decide)
  else
    `(tactic| first | trivial | simp | rfl | decide)

mutual
/-- §17 B1: a proof of the closed proposition `t` from a producer theorem with `t`'s head, unified with `t`; leftover
arguments from phase-A candidates (data) or the tactic (propositions). Only an mvar-free proof counts. -/
partial def producerProof (prods : Producers) (t : Expr) (guarded : Bool := false) : MetaM (Option Expr) := do
  let t ← instantiateMVars t
  let some h := t.consumeMData.getAppFn.constName? | return none
  for (hd, thm, _) in prods do
    if hd != h then continue
    let r ← withoutModifyingState do
      try
        let c ← mkConstWithFreshMVarLevels thm
        let (mvs, _, concl) ← forallMetaTelescopeReducing (← inferType c)
        unless ← isDefEq concl t do return none
        for mv in mvs do
          let mv' ← instantiateMVars mv
          if mv'.isMVar then
            let ty ← instantiateMVars (← inferType mv')
            if ← isProp ty then
              let some p ← runTac ty (← hypTac (some { producers := prods, guarded := guarded })) | return none
              mv'.mvarId!.assign p
            else
              let some w := (← witnessCands ty 1 none)[0]? | return none
              unless ← isDefEq mv' w do return none
        let pf ← instantiateMVars (mkAppN c mvs)
        if pf.hasMVar || pf.hasLevelMVar then return none
        return some pf
      catch _ => return none
    if r.isSome then return r
  return none

/-- §21 D1/D2: fill the metavariables `mvs` (in order): data by phase A's first candidate, propositions by the guarded
tactic, then the producer theorems, then (depth permitting) canonical producers. -/
partial def fillMVars (pb : PhaseB) (mvs : Array Expr) (depth : Nat) : MetaM Bool := do
  for mv in mvs do
    let mv' ← instantiateMVars mv
    if mv'.isMVar then
      let ty ← instantiateMVars (← inferType mv')
      if ← isProp ty then
        let mut p? ← runTac ty (← hypTac (some pb))
        if p?.isNone then p? ← producerProof pb.producers ty pb.guarded
        if p?.isNone && depth > 0 then p? := (← producerApplyCanon pb pb.producers ty (depth - 1))[0]?
        let some p := p? | return false
        mv'.mvarId!.assign p
      else
        let some w := (← witnessCands ty 1 none)[0]? | return false
        unless ← isDefEq mv' w do return false
  return true

/-- §21: values of the closed type `t` from the producers in `table` with `t`'s head, by unification with their
canonical types; leftover arguments filled. For a proposition, the first proof only. -/
partial def producerApplyCanon (pb : PhaseB) (table : Producers) (t : Expr) (depth : Nat) : MetaM (Array Expr) := do
  let t ← instantiateMVars t
  let some h := t.consumeMData.getAppFn.constName? | return #[]
  let isP ← isProp t
  let mut out : Array Expr := #[]
  for (hd, nm, _) in table do
    if hd != h then continue
    let r ← withoutModifyingState do
      try
        let some (c, cty) ← canonConst pb nm | return none
        let (mvs, _, concl) ← forallMetaTelescopeReducing cty
        unless ← isDefEq concl t do return none
        unless ← fillMVars pb mvs depth do return none
        let v ← instantiateMVars (mkAppN c mvs)
        if v.hasMVar || v.hasLevelMVar || v.hasSorry then return none
        return some v
      catch _ => return none
    if let some v := r then
      unless out.contains v do out := out.push v
      if isP then return out
  return out

/-- v2 (§14): ordered witness candidates for a kept leading binder: `0`, `1`, `2`, `default`, a structure built from
its constructor, `Classical.arbitrary`; each also after `whnfD`. A `Prop` binder gets one candidate, its proof.
v3 phase B (`pb = some _`): numerals `1, 2, 0` (B3), and a `Prop` binder whose tactic proof fails tries the producer
theorems (B1). -/
partial def witnessCands (t : Expr) (depth : Nat) (pb : Option PhaseB) : MetaM (Array Expr) := do
  if ← isProp t then
    if let some p ← runTac t (← hypTac pb) then return #[p]
    if let some b := pb then
      if let some p ← producerProof b.producers t b.guarded then return #[p]
      -- §21 phase D: canonical producer theorems
      if b.lookahead then
        if let some p := (← producerApplyCanon b b.producers t 2)[0]? then return #[p]
      -- §38 (phase E): more hypothesis tactics, last
      if b.eqAtoms then
        if let some p ← firstCapped capE t #[← `(tactic| (simp [exists_ne, faith_exists_ne']; done)),
            ← `(tactic| (faith_cases; done)), ← `(tactic| (aesop; done))] then
          return #[p]
        -- §38a: last, the same with the assignment's pool inequalities as hypotheses (`faith_cases` reads its case
        -- split constants from them)
        if !b.habs.isEmpty then
          let habTys ← b.habs.mapM inferType
          let g ← habTys.foldrM (fun h acc => pure (mkForall `hab .default h acc)) t
          if let some p ← firstCapped capE g #[← `(tactic| (intros; simp_all [exists_ne, faith_exists_ne']; done)),
              ← `(tactic| (faith_cases; done))] then
            return #[mkAppN p b.habs]
    return #[]
  match t.consumeMData with
  | .sort u => return #[mkConst ``PUnit [u]]
  | _ =>
    if (← isClass? t).isSome then
      return match ← (try some <$> synthInstance t catch _ => pure none) with
        | some i => #[i]
        | none => #[]
    let w ← (try whnfD t catch _ => pure t)
    let mut out : Array Expr := #[]
    -- §21 D1 (phase D): data producers for a structure-typed binder, first
    if let some b := pb then
      if b.lookahead then out := out ++ (← producerApplyCanon b b.dataProducers t 2)
    for t' in (if w == t then #[t] else #[t, w]) do
      for n in (if pb.isSome then [1, 2, 0] else [0, 1, 2]) do
        if let some v ← (try some <$> mkNumeral t' n catch _ => pure none) then out := out.push v
      if let some v ← (try some <$> mkAppOptM ``Inhabited.default #[t', none] catch _ => pure none) then
        out := out.push v
      if depth > 0 then
        if let some v ← structInhabitant t' (depth - 1) pb then out := out.push v
      if let some v ← (try some <$> mkAppOptM ``Classical.arbitrary #[t', none] catch _ => pure none) then
        out := out.push v
    return out

/-- An inhabitant of a structure type built from its constructor, each field from its first candidate. -/
partial def structInhabitant (t : Expr) (depth : Nat) (pb : Option PhaseB) : MetaM (Option Expr) := do
  let t ← (try whnfD t catch _ => pure t)
  let .const n us := t.getAppFn | return none
  let env ← getEnv
  unless isStructure env n do return none
  let ctor := getStructureCtor env n
  let params := t.getAppArgs
  unless params.size == ctor.numParams do return none
  let mut acc := mkAppN (mkConst ctor.name us) params
  for _ in [0:ctor.numFields] do
    match (← whnfD (← inferType acc)).consumeMData with
    | .forallE _ ft _ _ =>
      let cs ← witnessCands ft depth pb
      let some c := cs[0]? | return none
      acc := mkApp acc c
    | _ => return none
  return some acc
end

/-- §21 D2: candidates for a binder `x : t` (body `b`) determined by a later binder. The later binders become
metavariables; a later binder whose type mentions `x` and whose head has producers is unified with each producer's
canonical conclusion. A value that mentions a later binder is discarded; leftover producer arguments are filled. -/
def lookaheadCands (pb : PhaseB) (t b : Expr) : MetaM (Array Expr) := do
  if ← isProp t then return #[]
  let mut out : Array Expr := #[]
  let x ← mkFreshExprMVar t
  let (ms, _, _) ← forallMetaTelescopeReducing (b.instantiate1 x)
  for m in ms do
    let mt ← instantiateMVars (← inferType m)
    unless (mt.findMVar? (· == x.mvarId!)).isSome do continue
    let some h := mt.consumeMData.getAppFn.constName? | continue
    let table := if ← isProp mt then pb.producers else pb.dataProducers
    for (hd, nm, _) in table do
      if hd != h then continue
      let r ← withoutModifyingState do
        try
          let some (_, cty) ← canonConst pb nm | return none
          let (_, _, concl) ← forallMetaTelescopeReducing cty
          unless ← isDefEq mt concl do return none
          let v ← instantiateMVars x
          if v.isMVar then return none
          if ms.any (fun m' => (v.findMVar? (· == m'.mvarId!)).isSome) then return none
          let left := (← getMVars v).map mkMVar
          unless ← fillMVars pb left 2 do return none
          let v ← instantiateMVars v
          if v.hasMVar || v.hasLevelMVar || v.hasSorry then return none
          return some v
        catch _ => return none
      if let some v := r then
        unless out.contains v do out := out.push v
  return out

/-- Instantiate the leading binders with backtracking over the candidates, until the residue is refuted (§14). -/
partial def instLeadingBT (F : Expr) (acc : Array Expr) (refute : Expr → MetaM (Option Expr))
    (fuel : IO.Ref Nat) (pb : Option PhaseB) : MetaM (Option (Array Expr × Expr)) := do
  match (← whnfR F).consumeMData with
  | .forallE _ t b _ =>
    let la ← match pb with
      | some p => if p.lookahead then lookaheadCands p t b else pure #[]
      | none => pure #[]
    for w in la ++ (← witnessCands t 2 pb) do
      if (← fuel.get) == 0 then return none
      fuel.modify (· - 1)
      if let some r ← instLeadingBT (b.instantiate1 w) (acc.push w) refute fuel pb then return some r
    return none
  | res =>
    match ← refute res with
    | some p => return some (acc, p)
    | none => return none

/-- `0` and a nonzero value of `T`, built in the current context: `0`/`1` by numerals, else, after `whnfD` to a
function type, the constant functions. -/
partial def zeroOne (T : Expr) : MetaM (Option (Expr × Expr)) := do
  let z? ← (try some <$> mkNumeral T 0 catch _ => pure none)
  let o? ← (try some <$> mkNumeral T 1 catch _ => pure none)
  if let (some z, some o) := (z?, o?) then return some (z, o)
  match (← (try whnfD T catch _ => pure T)).consumeMData with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x => do
      match ← zeroOne (b.instantiate1 x) with
      | some (z, o) => return some (← mkLambdaFVars #[x] z, ← mkLambdaFVars #[x] o)
      | none => return none
  | _ => return none

/-- §17 B2: is the closed atom key a projection `fun xs => xᵢ` (a bare bound variable)? -/
def isProjectionKey (key : Expr) : MetaM Bool :=
  lambdaTelescope key fun xs body => pure (body.isFVar && xs.contains body)

/-- A countermodel: the certificate `¬ S`, the atom assignment, the witnesses of the kept binders, and the pool
inequalities the refutation may use (stored for test 0 and for step 2, prereg §23). -/
structure CM where
  cert : Expr
  vals : Array Expr
  ws : Array Expr
  habs : Array Expr
  deriving Inhabited

/-- A kernel-checkable proof of `¬ S`, `S = ∀ atoms, R'`, or `none`. `tries` counts the assignments attempted.
`keys` are the original atoms (closed). Phase A (`pb = none`) is v2's search exactly. Phase B (§17): projection atoms
take their key (B2), witnesses as in `witnessCands` (B1, B3), and a stronger refutation (B4). -/
def countermodel (lvl : Nat) (keys : Array Expr) (S : Expr) (pb : Option PhaseB) : MetaM (Option CM × Nat) := do
  let k := keys.size
  let proj ← keys.mapM fun key => if pb.isSome then isProjectionKey key else pure false
  forallBoundedTelescope S (some k) fun avs body => do
    let props ← IO.mkRef #[]
    let eqs ← IO.mkRef #[]
    polar lvl avs 1 body props eqs
    let types ← avs.mapM inferType
    -- value choices per atom: Prop atoms `true`/`false` constants; term atoms index 0/1 into a two-element pool
    let isPropAtom ← types.mapM fun ty => forallTelescope ty fun _ r => pure r.isProp
    -- preferred assignment (bit = true means: True for a Prop atom, the second constant for a term atom)
    let mut pref : Array Bool := types.map fun _ => false
    for (i, p) in ← props.get do
      if p < 0 then pref := pref.set! i true
    let mut assigned : Array Bool := types.map fun _ => false
    for (i, j, p) in ← eqs.get do
      if !assigned[i]! then assigned := assigned.set! i true
      if !assigned[j]! then
        assigned := assigned.set! j true
        pref := pref.set! j (if p > 0 then !pref[i]! else pref[i]!)
    let mut cands : Array (Array Bool) := #[pref]
    for i in [0:avs.size] do cands := cands.push (pref.set! i (!pref[i]!))
    cands := cands.push (avs.map fun _ => false)
    cands := cands.push (avs.map fun _ => true)
    cands := (cands.toList.eraseDups).toArray.extract 0 16
    let mut tries := 0
    for bits in cands do
      tries := tries + 1
      -- build the assignment
      let mut vals : Array Expr := #[]
      let mut habs : Array Expr := #[]
      let mut ok := true
      for i in [0:avs.size] do
        let v? : Option (Expr × Option Expr) ← forallTelescope types[i]! fun ds r => do
          if isPropAtom[i]! then
            return some (← mkLambdaFVars ds (if bits[i]! then mkConst ``True else mkConst ``False), none)
          -- §17 B2 (phase B only): a projection atom keeps its own value, the identity on its variable
          if proj[i]! then return some (keys[i]!, none)
          if !(ds.any (fun d => r.containsFVar d.fvarId!)) then
            if let some (a, b, hab) ← pairPool r then
              return some (← mkLambdaFVars ds (if bits[i]! then b else a), some hab)
          -- v2: dependent (or not `Nontrivial`): `0` versus a nonzero value, built inside the telescope
          match ← zeroOne r with
          | some (z, o) => return some (← mkLambdaFVars ds (if bits[i]! then o else z), none)
          | none => return none
        match v? with
        | some (v, h?) =>
          vals := vals.push v
          if let some h := h? then habs := habs.push h
        | none => ok := false
      unless ok do continue
      let F := (← instantiateForall S vals).headBeta
      -- refute a residue, with every pool's `a ≠ b` available (phase B, §17 B4: also `b ≠ a`)
      let habsAll ← if pb.isSome then do pure (habs ++ (← habs.mapM fun h => mkAppM ``Ne.symm #[h])) else pure habs
      let habTys ← habsAll.mapM inferType
      let tacA ← `(tactic| first | simp_all | simp_all [funext_iff] | aesop | decide)
      let tacB ← `(tactic|
        first | simp_all | simp_all [funext_iff] | simp_all [← Matrix.ext_iff, funext_iff] | aesop | decide)
      -- v4 phase C (§19): every alternative must close the goal
      let tacC ← `(tactic|
        first | (simp_all; done) | (simp_all [funext_iff]; done) | (simp_all [← Matrix.ext_iff, funext_iff]; done) | (aesop; done) | decide)
      let refuteRes : Expr → MetaM (Option Expr) := fun res => do
        withLocalDeclsDND (habTys.map fun t => (`hab, t)) fun hs => do
          match ← runTac (mkNot res) (if pb.any (·.guarded) then tacC else if pb.isSome then tacB else tacA) with
          | some p => pure (some (mkAppN (← mkLambdaFVars hs p) habsAll))
          | none => pure none
      let fuel ← IO.mkRef 64
      let some (ws, refute) ← instLeadingBT F #[] refuteRes fuel pb | continue
      let cm ← withLocalDeclD `h S fun h => do
        mkLambdaFVars #[h] (mkApp refute (mkAppN h (vals ++ ws)))
      return (some { cert := cm, vals, ws, habs := habsAll }, tries)
    return (none, tries)

/-- §36 phase E: `countermodel` with a richer model class. A `Prop` atom with bound variables may also take
`fun ds => dᵢ = c` (`c` from the two-constant pool of `dᵢ`'s type) or `fun ds => dᵢ = dⱼ` (same type). Assignments:
the phase-A ones (polarity-preferred and single flips), every single replacement of one atom by one of its equality
values, and two joint ones (every such atom at its first, or at its last, equality value); at most 48. The refutation
adds `not_iff`, `not_exists`, `not_forall`, `exists_ne` and `grind`. -/
def countermodelE (lvl : Nat) (keys : Array Expr) (S : Expr) (pb : Option PhaseB) : MetaM (Option CM × Nat) := do
  let k := keys.size
  let proj ← keys.mapM fun key => if pb.isSome then isProjectionKey key else pure false
  forallBoundedTelescope S (some k) fun avs body => do
    let props ← IO.mkRef #[]
    let eqs ← IO.mkRef #[]
    polar lvl avs 1 body props eqs
    let types ← avs.mapM inferType
    let isPropAtom ← types.mapM fun ty => forallTelescope ty fun _ r => pure r.isProp
    let mut pref : Array Bool := types.map fun _ => false
    for (i, p) in ← props.get do
      if p < 0 then pref := pref.set! i true
    let mut assigned : Array Bool := types.map fun _ => false
    for (i, j, p) in ← eqs.get do
      if !assigned[i]! then assigned := assigned.set! i true
      if !assigned[j]! then
        assigned := assigned.set! j true
        pref := pref.set! j (if p > 0 then !pref[i]! else pref[i]!)
    -- value options per atom: 0/1 as in phases A–D; from 2 on, a `Prop` atom's equality values. Each option carries
    -- the pool inequalities its refutation may use. `oldN` = the v10-as-registered options; §38a's come after them.
    let mut opts : Array (Array (Expr × Array Expr)) := #[]
    let mut oldN : Array Nat := #[]
    let mut ok := true
    -- the data arguments of an atom: not `Prop`, not a class
    let dataArg (d : Expr) : MetaM Bool := do
      let T ← inferType d
      return !(← isProp T) && (← isClass? T).isNone
    for i in [0:avs.size] do
      let os : Option (Array (Expr × Array Expr) × Nat) ← forallTelescope types[i]! fun ds r => do
        if isPropAtom[i]! then
          let mut out : Array (Expr × Array Expr) :=
            #[(← mkLambdaFVars ds (mkConst ``False), #[]), (← mkLambdaFVars ds (mkConst ``True), #[])]
          -- binary equalities first (they separate ∀∃ from ∃∀ under binary dependence), then unary ones
          for i1 in [0:ds.size] do
            for i2 in [i1 + 1:ds.size] do
              let T1 ← inferType ds[i1]!
              if ← isProp T1 then continue
              if (← isClass? T1).isSome then continue
              if ← isDefEq T1 (← inferType ds[i2]!) then
                out := out.push (← mkLambdaFVars ds (← mkEq ds[i1]! ds[i2]!), #[])
          for d in ds do
            let T ← inferType d
            if ← isProp T then continue
            if (← isClass? T).isSome then continue
            if let some (a, b, hab) ← pairPool T then
              out := out.push (← mkLambdaFVars ds (← mkEq d a), #[hab])
              out := out.push (← mkLambdaFVars ds (← mkEq d b), #[hab])
          let n0 := out.size
          -- §38a: an iff of two unary equalities, for two data arguments of different types (∀∃ against ∃∀ when
          -- the dependence crosses types)
          for i1 in [0:ds.size] do
            for i2 in [i1 + 1:ds.size] do
              let d1 ← dataArg ds[i1]!
              let d2 ← dataArg ds[i2]!
              unless d1 && d2 do continue
              if ← isDefEq (← inferType ds[i1]!) (← inferType ds[i2]!) then continue
              let some (a1, _, h1) ← pairPool (← inferType ds[i1]!) | continue
              let some (a2, _, h2) ← pairPool (← inferType ds[i2]!) | continue
              out := out.push (← mkLambdaFVars ds (mkIff (← mkEq ds[i1]! a1) (← mkEq ds[i2]! a2)), #[h1, h2])
          return some (out, n0)
        if proj[i]! then return some (#[(keys[i]!, #[]), (keys[i]!, #[])], 2)
        if !(ds.any (fun d => r.containsFVar d.fvarId!)) then
          if let some (a, b, hab) ← pairPool r then
            let mut out : Array (Expr × Array Expr) := #[(← mkLambdaFVars ds a, #[hab]), (← mkLambdaFVars ds b, #[hab])]
            -- §38a: indicators into the pool, of an equality of two arguments of the same type (both orientations),
            -- then of a unary equality
            let ind (c : Expr) (x y : Expr) : MetaM Expr := do
              mkAppOptM ``ite #[some r, some c, some (mkApp (mkConst ``Classical.propDecidable) c), some x, some y]
            for i1 in [0:ds.size] do
              for i2 in [i1 + 1:ds.size] do
                let d1 ← dataArg ds[i1]!
                let d2 ← dataArg ds[i2]!
                unless d1 && d2 do continue
                unless ← isDefEq (← inferType ds[i1]!) (← inferType ds[i2]!) do continue
                let c ← mkEq ds[i1]! ds[i2]!
                out := out.push (← mkLambdaFVars ds (← ind c b a), #[hab])
                out := out.push (← mkLambdaFVars ds (← ind c a b), #[hab])
            for d in ds do
              unless ← dataArg d do continue
              let some (a1, _, h1) ← pairPool (← inferType d) | continue
              let c ← mkEq d a1
              out := out.push (← mkLambdaFVars ds (← ind c b a), #[hab, h1])
              out := out.push (← mkLambdaFVars ds (← ind c a b), #[hab, h1])
            return some (out, 2)
        match ← zeroOne r with
        | some (z, o) => return some (#[(← mkLambdaFVars ds z, #[]), (← mkLambdaFVars ds o, #[])], 2)
        | none => return none
      match os with
      | some (o, n0) =>
        -- §38b: a pool inequality built for a dependent argument type (`Matrix (Fin (N + 1)) …`) mentions the
        -- atom's own arguments and cannot leave the telescope (atom argument types are closed, so a legitimate one is
        -- closed); the option stays, without it
        let o := o.map fun (v, hs) => (v, hs.filter fun h => !h.hasFVar)
        opts := opts.push o
        oldN := oldN.push n0
      | none => ok := false
    unless ok do return (none, 0)
    let base : Array Nat := pref.map fun b => if b then 1 else 0
    let mut cands : Array (Array Nat) := #[base]
    for i in [0:avs.size] do cands := cands.push (base.set! i (if base[i]! == 0 then 1 else 0))
    for i in [0:avs.size] do
      for j in [2:oldN[i]!] do cands := cands.push (base.set! i j)
    cands := cands.push (base.mapIdx fun i b => if oldN[i]! > 2 then 2 else b)
    cands := cands.push (base.mapIdx fun i b => if oldN[i]! > 2 then oldN[i]! - 1 else b)
    cands := (cands.toList.eraseDups).toArray.extract 0 48
    -- §38: two more per equality value, after v9's: every other `Prop` atom `True`, and every other `False`
    let mut more : Array (Array Nat) := #[]
    for i in [0:avs.size] do
      for j in [2:oldN[i]!] do
        more := more.push ((base.mapIdx fun i' b => if isPropAtom[i']! then 1 else b).set! i j)
        more := more.push ((base.mapIdx fun i' b => if isPropAtom[i']! then 0 else b).set! i j)
    cands := ((cands ++ more).toList.eraseDups).toArray.extract 0 96
    -- §38a: then every single replacement by one of the new options (iff of equalities, indicators), and each with
    -- its partner constants flipped; at most 32 more
    let mut newer : Array (Array Nat) := #[]
    for i in [0:avs.size] do
      for j in [oldN[i]!:(opts[i]!).size] do
        newer := newer.push (base.set! i j)
        newer := newer.push ((base.mapIdx fun i' b => if i' != i && !isPropAtom[i']! then 1 - b else b).set! i j)
    cands := ((cands ++ newer).toList.eraseDups).toArray.extract 0 128
    -- the refutation alternatives, in v10's order (§38a: each under its own cap)
    let tacE : Array (TSyntax `tactic) := #[← `(tactic| (simp_all; done)), ← `(tactic| (simp_all [funext_iff]; done)),
      ← `(tactic| (simp_all [not_iff, not_exists, not_forall, exists_ne, exists_eq', exists_eq]; done)),
      ← `(tactic| (aesop; done)), ← `(tactic| decide),
      ← `(tactic| (simp_all [not_iff, not_exists, not_forall, exists_ne, faith_exists_ne', exists_eq', exists_eq]; done)),
      ← `(tactic| (faith_pool; done))]
    let mut tries := 0
    for idx in cands do
      tries := tries + 1
      let vals : Array Expr := idx.mapIdx fun i j => ((opts[i]!)[j]!).1
      let habs : Array Expr := (idx.mapIdx fun i j => ((opts[i]!)[j]!).2).flatten
      let F := (← instantiateForall S vals).headBeta
      let habsAll ← do pure (habs ++ (← habs.mapM fun h => mkAppM ``Ne.symm #[h]))
      let habTys ← habsAll.mapM inferType
      let refuteRes : Expr → MetaM (Option Expr) := fun res => do
        withLocalDeclsDND (habTys.map fun t => (`hab, t)) fun hs => do
          match ← firstCapped capE (mkNot res) tacE with
          | some p => pure (some (mkAppN (← mkLambdaFVars hs p) habsAll))
          | none => pure none
      let fuel ← IO.mkRef 32
      let pbH := pb.map fun b => { b with habs := habsAll }
      let some (ws, refute) ← instLeadingBT F #[] refuteRes fuel pbH | continue
      let cm ← withLocalDeclD `h S fun h => do
        mkLambdaFVars #[h] (mkApp refute (mkAppN h (vals ++ ws)))
      return (some { cert := cm, vals, ws, habs := habsAll }, tries)
    return (none, tries)

/-- Add a theorem through the kernel; `true` iff it is accepted. -/
def kernelAdd (nm : Name) (ty val : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  let val ← instantiateMVars val
  -- audit (§15): the kernel accepts `sorryAx`, which error recovery inserts into a declaration that fails to
  -- elaborate; a certificate must be sorry-free, mvar-free and depend on the standard axioms only
  if ty.hasSorry || val.hasSorry || ty.hasMVar || val.hasMVar then return false
  let us := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  let decl : Declaration := .thmDecl { name := nm, levelParams := us, type := ty, value := val }
  unless ← ((do addDecl decl; pure true) <|> pure false) do return false
  let axs ← collectAxioms nm
  return axs.all fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound

/-- Per reference and level: the schema `∀ atoms, R'` and its countermodel status (cached). `phase` is where the
countermodel was found: `"A"` (v2's search), `"B"` (§17), or `""`. -/
structure RefLevel where
  valid : Bool := false
  s2 : Option Expr := none
  keys2 : Array Expr := #[]
  cm2 : Bool := false
  same2 : Bool := false
  schemaR : Expr
  countermodel : Bool
  tries : Nat
  atoms : Nat
  phase : String := ""
  triesB : Nat := 0
  timeoutA : Bool := false
  timeoutB : Bool := false
  triesC : Nat := 0
  timeoutC : Bool := false
  triesD : Nat := 0
  timeoutD : Bool := false
  audit : String := ""
  cm : Option CM := none
  cmKeys : Array Expr := #[]
  cmSchema : Expr := default
  zeroParams : List Name := []
  cmHash : UInt64 := 0
  deriving Inhabited

def freshName (base : String) : MetaM Name := do
  pure (`StatementCheck.cert ++ Name.mkSimple base ++ (← mkFreshId))

/-- §36: is `S = ∀ atoms, R'` provable (R′ valid at this level)? Kernel-checked and audited. -/
def proveValid (S : Expr) : MetaM Bool := do
  let r ← budgeted (runTac S (← `(tactic|
    (intros; first | (tauto; done) | (simp_all; done) | (aesop; done) | (grind; done)))))
  match r.1.join with
  | some pf => kernelAdd (← freshName "valid") S pf
  | none => pure false

def refLevelFrom (lvl : Nat) (S : Expr) (keys : Array Expr) : MetaM (Option RefLevel) := do
  -- phase A: v2's search, unchanged, under its own budget
  let resA ← budgeted (countermodel lvl keys S none)
  let (cmA?, tries) := resA.1.getD (none, 0)
  if let some cmr := cmA? then
    if ← kernelAdd (← freshName "cm") (mkNot S) cmr.cert then
      return some { schemaR := S, countermodel := true, tries, atoms := keys.size, phase := "A",
                    timeoutA := resA.1.isNone, cm := some cmr, cmKeys := keys, cmSchema := S,
                    cmHash := mixHash (hash S) (hash cmr.cert) }
  -- phase B (§17): only where phase A found nothing, under a fresh budget
  let prods ← producerTable
  let resB ← budgeted (countermodel lvl keys S (some { producers := prods }))
  let (cmB?, triesB) := resB.1.getD (none, 0)
  if let some cmr := cmB? then
    if ← kernelAdd (← freshName "cmB") (mkNot S) cmr.cert then
      return some { schemaR := S, countermodel := true, tries, atoms := keys.size, phase := "B", triesB,
                    timeoutA := resA.1.isNone, timeoutB := resB.1.isNone, cm := some cmr, cmKeys := keys,
                    cmSchema := S, cmHash := mixHash (hash S) (hash cmr.cert) }
  -- phase C (§19): only where A and B found nothing; B's settings with the guarded combinators, a fresh budget
  let resC ← budgeted (countermodel lvl keys S (some { producers := prods, guarded := true }))
  let (cmC?, triesC) := resC.1.getD (none, 0)
  if let some cmr := cmC? then
    if ← kernelAdd (← freshName "cmC") (mkNot S) cmr.cert then
      return some { schemaR := S, countermodel := true, tries, atoms := keys.size, phase := "C", triesB, triesC,
                    timeoutA := resA.1.isNone, timeoutB := resB.1.isNone, timeoutC := resC.1.isNone,
                    cm := some cmr, cmKeys := keys, cmSchema := S, cmHash := mixHash (hash S) (hash cmr.cert) }
  -- phase D (§21): only where A–C found nothing; universes set to 0 (D3), data producers, lookahead
  let audit := (if cmA?.isSome then "A" else "") ++ (if cmB?.isSome then "B" else "") ++
    (if cmC?.isSome then "C" else "")
  let ps := (collectLevelParams (keys.foldl (fun st k => collectLevelParams st k) {}) S).params.toList
  let zeros := ps.map fun _ => Level.zero
  let S0 := S.instantiateLevelParams ps zeros
  let keys0 := keys.map (·.instantiateLevelParams ps zeros)
  let cache ← IO.mkRef (#[] : Array (Name × Expr))
  let dprods ← dataProducerTable
  let pbD : PhaseB :=
    { producers := prods, guarded := true, dataProducers := dprods, lookahead := true, canonCache := some cache }
  let resD ← budgeted (countermodel lvl keys0 S0 (some pbD))
  let (cmD?, triesD) := resD.1.getD (none, 0)
  let ok ← match cmD? with
    | some cmr => kernelAdd (← freshName "cmD") (mkNot S0) cmr.cert
    | none => pure false
  let audit := audit ++ (if cmD?.isSome && !ok then "D" else "")
  -- phase E (§36): only where A–D found nothing; D's settings with the equality atoms, a fresh budget
  if !ok then
    let resE ← budgeted (countermodelE lvl keys0 S0 (some { pbD with eqAtoms := true }))
    if let some cmr := (resE.1.getD (none, 0)).1 then
      if ← kernelAdd (← freshName "cmE") (mkNot S0) cmr.cert then
        return some { schemaR := S, countermodel := true, tries, atoms := keys.size, phase := "E", triesB, triesC,
                      triesD, timeoutA := resA.1.isNone, timeoutB := resB.1.isNone, timeoutC := resC.1.isNone,
                      timeoutD := resD.1.isNone, audit, cm := some cmr, cmKeys := keys0, cmSchema := S0,
                      zeroParams := ps, cmHash := mixHash (hash S0) (hash cmr.cert) }
  -- §36 cause: is R′ valid at this level?
  let valid ← if ok then pure false else proveValid S
  pure (some { valid, schemaR := S, countermodel := ok, tries, atoms := keys.size, phase := if ok then "D" else "",
               triesB, timeoutA := resA.1.isNone, timeoutB := resB.1.isNone, triesC,
               timeoutC := resC.1.isNone, triesD, timeoutD := resD.1.isNone, audit,
               cm := if ok then cmD? else none, cmKeys := keys0, cmSchema := S0, zeroParams := ps,
               cmHash := match cmD? with | some c => mixHash (hash S0) (hash c.cert) | none => 0 })

def refLevel (lvl : Nat) (nfR : Expr) : MetaM (Option RefLevel) := do
  -- the abstraction is budgeted too: run 1 of the checker was OOM-killed with it unbudgeted (prereg §12)
  let some (S, keys) := (← budgeted (schema lvl #[nfR] (fun gs => pure gs[0]!))).1 | return none
  refLevelFrom lvl S keys

/-- §36: R's pass-2 schemas and countermodels, stored in its `RefLevel`s (the pass-1 result is reused when the pass-2
schema is the same). -/
def addPass2 (R : Expr) (rl : Array RefLevel) : MetaM (Array RefLevel) := do
  let proj := isProjectDef (← getEnv)
  let some nfR2 ← canon2 proj R | return rl
  let mut out := rl
  for lvl in [1, 2] do
    if h : lvl - 1 < rl.size then
      let r := rl[lvl - 1]
      let some (S2, keys2) := (← budgeted (schema2 lvl #[nfR2] (fun gs => pure gs[0]!))).1 | continue
      if S2 == r.schemaR then
        out := out.set! (lvl - 1) { r with s2 := some S2, keys2, cm2 := r.countermodel, same2 := true }
      else
        let r2 := (← refLevelFrom lvl S2 keys2).getD default
        out := out.set! (lvl - 1) { r with s2 := some S2, keys2, cm2 := r2.countermodel, same2 := false }
  return out

/-! **Skeleton gauge fixing** (prereg §15): a proof-producing canonicaliser of the logical symmetries. It orders
the arguments of `∧ ∨ ↔` and the sides of `=` by a key made of node kinds and shared atom indices, and builds
`e ↔ canon e` by congruence plus `and_comm`, `or_comm`, `Iff.comm`, `eq_comm` at the swapped nodes. Kept parts
are never rewritten and never compared by term order (simp's ordered rewriting did both, and hung on a statement
whose kept parts are large, §15). -/

/-- Node kinds and atom indices of a skeleton term, in pre-order; kept parts contribute `0`. With `refined` (§17 B5),
an atom occurrence also records the context positions of its bound-variable arguments, so `a ρ` and `a F` differ. -/
partial def skelKey (avs : Array Expr) (e : Expr) (refined : Bool := false) : MetaM (List Nat) := do
  let skelKey (avs : Array Expr) (e : Expr) := skelKey avs e refined
  let e := e.consumeMData
  match e with
  | .forallE n t b bi =>
    if b.hasLooseBVars then
      withLocalDecl n bi t fun x => return 1 :: (← skelKey avs (b.instantiate1 x))
    else
      return 2 :: ((← skelKey avs t) ++ (← skelKey avs b))
  | _ =>
    if let some i := avs.findIdx? (· == e.getAppFn) then
      if refined then
        let mut ks : List Nat := [100 + i]
        for a in e.getAppArgs do
          if a.isFVar then
            let d ← a.fvarId!.getDecl
            ks := ks ++ [1000 + d.index]
          else
            ks := ks ++ [0]
        return ks
      return [100 + i]
    if e.isAppOfArity ``And 2 then return 3 :: ((← skelKey avs (e.getArg! 0)) ++ (← skelKey avs (e.getArg! 1)))
    if e.isAppOfArity ``Or 2 then return 4 :: ((← skelKey avs (e.getArg! 0)) ++ (← skelKey avs (e.getArg! 1)))
    if e.isAppOfArity ``Iff 2 then return 5 :: ((← skelKey avs (e.getArg! 0)) ++ (← skelKey avs (e.getArg! 1)))
    if e.isAppOfArity ``Not 1 then return 6 :: (← skelKey avs (e.getArg! 0))
    if e.isAppOfArity ``Eq 3 then return 8 :: ((← skelKey avs (e.getArg! 1)) ++ (← skelKey avs (e.getArg! 2)))
    if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam n t b bi => return ← withLocalDecl n bi t fun x => return 7 :: (← skelKey avs (b.instantiate1 x))
      | _ => return [0]
    if e.isConstOf ``True then return [9]
    if e.isConstOf ``False then return [10]
    return [0]

def keyLt (a b : List Nat) : Bool := decide (a < b)

/-- `(e', proof of e ↔ e')`, `e'` the skeleton-canonical form of `e` at level `lvl`. -/
partial def canonProof (lvl : Nat) (avs : Array Expr) (e : Expr) (refined : Bool := false) :
    MetaM (Expr × Expr) := do
  let canonProof (lvl : Nat) (avs : Array Expr) (e : Expr) := canonProof lvl avs e refined
  let skelKey (avs : Array Expr) (e : Expr) := skelKey avs e refined
  let e := e.consumeMData
  let refl (x : Expr) : MetaM (Expr × Expr) := do return (x, ← mkAppM ``Iff.refl #[x])
  match e with
  | .forallE n t b bi =>
    let impl ← if b.hasLooseBVars then pure false else isProp t
    if impl then
      let (t', pt) ← canonProof lvl avs t
      let (b', pb) ← canonProof lvl avs b
      return (.forallE n t' b' bi, ← mkAppM ``imp_congr #[pt, pb])
    else
      withLocalDecl n bi t fun x => do
        let bx := b.instantiate1 x
        let (b', pb) ← canonProof lvl avs bx
        let pf ← mkAppOptM ``forall_congr' #[none, some (← mkLambdaFVars #[x] bx), some (← mkLambdaFVars #[x] b'),
          some (← mkLambdaFVars #[x] pb)]
        return (← mkForallFVars #[x] b', pf)
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      let c := e.getAppFn.constName!
      let (a', pa) ← canonProof lvl avs (e.getArg! 0)
      let (b', pb) ← canonProof lvl avs (e.getArg! 1)
      let congr := if c == ``And then ``and_congr else if c == ``Or then ``or_congr else ``iff_congr
      let comm := if c == ``And then ``and_comm else if c == ``Or then ``or_comm else ``Iff.comm
      let p ← mkAppM congr #[pa, pb]
      if keyLt (← skelKey avs b') (← skelKey avs a') then
        let pc ← mkAppOptM comm #[some a', some b']
        return (mkApp2 e.getAppFn b' a', ← mkAppM ``Iff.trans #[p, pc])
      return (mkApp2 e.getAppFn a' b', p)
    if e.isAppOfArity ``Not 1 then
      let (a', pa) ← canonProof lvl avs (e.getArg! 0)
      return (mkNot a', ← mkAppM ``not_congr #[pa])
    if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam n t b bi =>
        return ← withLocalDecl n bi t fun x => do
          let bx := b.instantiate1 x
          let (b', pb) ← canonProof lvl avs bx
          let q ← mkLambdaFVars #[x] b'
          let pf ← mkAppOptM ``exists_congr #[none, some (← mkLambdaFVars #[x] bx), some q,
            some (← mkLambdaFVars #[x] pb)]
          return (mkApp2 e.getAppFn (e.getArg! 0) q, pf)
      | _ => return ← refl e
    if lvl ≥ 2 && e.isAppOfArity ``Eq 3 then
      let a := e.getArg! 1
      let b := e.getArg! 2
      if keyLt (← skelKey avs b) (← skelKey avs a) then
        return (mkApp3 e.getAppFn (e.getArg! 0) b a, ← mkAppOptM ``eq_comm #[none, some a, some b])
      return ← refl e
    refl e

/-- A proof of `G = ∀ atoms, C' ↔ R'` when the two sides have the same skeleton-canonical form. -/
def canonEquiv (lvl k : Nat) (G : Expr) (refined : Bool := false) : MetaM (Option Expr) :=
  forallBoundedTelescope G (some k) fun avs body => do
    unless body.isAppOfArity ``Iff 2 do return none
    let (cc, pc) ← canonProof lvl avs (body.getArg! 0) refined
    let (rc, pr) ← canonProof lvl avs (body.getArg! 1) refined
    if cc == rc then
      return some (← mkLambdaFVars avs (← mkAppM ``Iff.trans #[pc, ← mkAppM ``Iff.symm #[pr]]))
    return none

/-- §27: is `e` a quantified formula: `∃`, or `∀` over a non-`Prop` or dependent binder? -/
def isQuantified (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 then return true
  match e with
  | .forallE _ t b _ => return b.hasLooseBVars || !(← isProp t)
  | _ => return false

/-- §27: the maximal quantified subformulas of a propositional skeleton (through `∧ ∨ ↔ ¬` and implications). -/
partial def quantSubs (e : Expr) (acc : IO.Ref (Array Expr)) : MetaM Unit := do
  if ← isQuantified e then
    unless (← acc.get).contains e do acc.modify (·.push e)
    return
  match e.consumeMData with
  | .forallE _ t b _ => quantSubs t acc; quantSubs b acc
  | e' =>
    if e'.isAppOfArity ``And 2 || e'.isAppOfArity ``Or 2 || e'.isAppOfArity ``Iff 2 then
      quantSubs (e'.getArg! 0) acc; quantSubs (e'.getArg! 1) acc
    else if e'.isAppOfArity ``Not 1 then quantSubs (e'.getArg! 0) acc

/-- §27: `a ↔ b` with the maximal quantified subformulas abstracted (by syntactic identity) as `Prop` variables,
closed by `tauto`, and instantiated back. Purely propositional; the subformulas stay opaque. -/
def atomizedLeaf (a b : Expr) : MetaM (Option Expr) := do
  let acc ← IO.mkRef #[]
  quantSubs a acc
  quantSubs b acc
  let subs ← acc.get
  if subs.isEmpty then return none
  withLocalDeclsDND (subs.mapIdx fun i _ => (Name.mkSimple s!"q{i}", mkSort Level.zero)) fun ps => do
    let repl (e : Expr) : Expr := e.replace fun t => (subs.findIdx? (· == t)).map (ps[·]!)
    match ← runTac (mkIff (repl a) (repl b)) (← `(tactic| (tauto; done))) with
    | some p =>
      let pf := mkAppN (← mkLambdaFVars ps p) subs
      return if ← isDefEq (← inferType pf) (mkIff a b) then some pf else none
    | none => return none

/-- §25 B6: `a ↔ b` for two skeleton-canonical forms, by descent through the binders they share (`∀`/`→` with the
same binder type by `forall_congr'`, `∃` with the same domain by `exists_congr`), and a local propositional tactic at
the first node where they differ. -/
partial def descendEquiv (a b : Expr) (sameSwap : Bool := true) (ext : Bool := true) : MetaM (Option Expr) := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return some (← mkAppM ``Iff.refl #[a])
  let leaf : MetaM (Option Expr) := do
    if let some p ← runTac (mkIff a b) (← `(tactic|
        first | (tauto; done) | (simp only [forall_const, exists_const]; done) | (simp only [forall_const, exists_const]; tauto))) then
      return some p
    -- §27: the quantified subformulas as atoms
    if let some p ← atomizedLeaf a b then return some p
    -- §38: last, miniscoping (§38b: pass 2 only)
    if !ext then return none
    runTac (mkIff a b) (← `(tactic|
      first | (simp only [forall_and, exists_and_left, exists_and_right, forall_const, exists_const]; done) | (simp only [forall_and, exists_and_left, exists_and_right, forall_const, exists_const]; tauto)))
  -- §38: adjacent binder transposition: `∀ x : A, ∀ y : B, φ` with `B` independent of `x`, against `∀ y : B, …`;
  -- transpose by `forall_swap` and continue. The transposed side is built inside the binders and descended outside
  -- them (§38a: a leaf run with `x`, `y` in context may use them as witnesses, leaking free variables).
  let transpose (n : Name) (ta ba : Expr) (bi : BinderInfo) (tb : Expr) (sameSwap' : Bool) : MetaM (Option Expr) := do
    match ba.consumeMData with
    | .forallE n2 tA2 bA2 bi2 =>
      if tA2.hasLooseBVars || tA2 != tb then return none
      let (swapPf, a') ← withLocalDecl n bi ta fun x => withLocalDecl n2 bi2 tA2 fun y => do
        let body := bA2.instantiateRev #[x, y]
        let pfun ← mkLambdaFVars #[x, y] body
        return (← mkAppOptM ``forall_swap #[some ta, some tA2, some pfun], ← mkForallFVars #[y, x] body)
      match ← descendEquiv a' b sameSwap' ext with
      | some pd => return some (← mkAppM ``Iff.trans #[swapPf, pd])
      | none => return none
    | _ => return none
  match a, b with
  | .forallE n ta ba bi, .forallE _ tb bb _ =>
    if ta != tb then
      if let some p ← leaf then return some p
      -- §38b: the transpositions in pass 2 only (pass-1 keys follow binder order, so a swap cannot close there)
      if !ext then return none
      return ← transpose n ta ba bi tb sameSwap
    let r? ← withLocalDecl n bi ta fun x => do
      let bx := ba.instantiate1 x
      let by' := bb.instantiate1 x
      match ← descendEquiv bx by' sameSwap ext with
      | some p =>
        let pf ← mkAppOptM ``forall_congr' #[none, some (← mkLambdaFVars #[x] bx), some (← mkLambdaFVars #[x] by'),
          some (← mkLambdaFVars #[x] p)]
        return some pf
      | none => return none
    match r? with
    | some p => return some p
    | none =>
      if let some p ← leaf then return some p
      -- §38a: the same transposition where the two binder types agree (the mismatch shows only below); at most once
      -- per descent path, so the search stays quadratic in the binder depth
      if sameSwap && ext then transpose n ta ba bi tb false else return none
  | _, _ =>
    if a.isAppOfArity ``Exists 2 && b.isAppOfArity ``Exists 2 && a.getArg! 0 == b.getArg! 0 then
      match (a.getArg! 1).consumeMData, (b.getArg! 1).consumeMData with
      | .lam n t ba bi, .lam _ _ bb _ =>
        let r? ← withLocalDecl n bi t fun x => do
          let bx := ba.instantiate1 x
          let by' := bb.instantiate1 x
          match ← descendEquiv bx by' sameSwap ext with
          | some p =>
            let pf ← mkAppOptM ``exists_congr #[none, some (← mkLambdaFVars #[x] bx),
              some (← mkLambdaFVars #[x] by'), some (← mkLambdaFVars #[x] p)]
            return some pf
          | none => return none
        if let some p := r? then return some p
      | _, _ => pure ()
    leaf

/-- §25 B6: a proof of `G = ∀ atoms, C' ↔ R'` from the B5-keyed canonical forms and `descendEquiv`. -/
def canonEquivB6 (lvl k : Nat) (G : Expr) (ext : Bool) : MetaM (Option Expr) :=
  forallBoundedTelescope G (some k) fun avs body => do
    unless body.isAppOfArity ``Iff 2 do return none
    let (cc, pc) ← canonProof lvl avs (body.getArg! 0) true
    let (rc, pr) ← canonProof lvl avs (body.getArg! 1) true
    let some pd ← descendEquiv cc rc true ext | return none
    let p ← mkAppM ``Iff.trans #[pc, ← mkAppM ``Iff.trans #[pd, ← mkAppM ``Iff.symm #[pr]]]
    return some (← mkLambdaFVars avs p)

/-- The level-k test of a candidate: (i) the schematic equivalence, (iii) re-instantiation. The countermodel (ii)
is per reference. Returns `(equivalence proved, re-instantiation ok, joint atoms)`. -/
def pairLevel (lvl : Nat) (C R nfC nfR : Expr) : MetaM (Bool × Bool × Nat × Bool × Bool) := do
  let (G, keys) ← schema lvl #[nfC, nfR] (fun gs => pure (mkIff gs[0]! gs[1]!))
  -- v2 (§14, amended §15): `Iff.rfl`, then skeleton gauge fixing (proof-producing, never touches kept parts), then
  -- the v1 tactics
  let mut pf? ← runTac G (← `(tactic| (intros; exact Iff.rfl)))
  if pf?.isNone then pf? ← (try canonEquiv lvl keys.size G catch _ => pure none)
  if pf?.isNone then pf? ← runTac G (← `(tactic| (intros; first | tauto | aesop | grind)))
  -- §17 B5: last, the canonicaliser with the tie-breaking key
  let mut viaB5 := false
  if pf?.isNone then
    pf? ← (try canonEquiv lvl keys.size G true catch _ => pure none)
    viaB5 := pf?.isSome
  -- §25 B6: last, descent by congruence with a local propositional tactic
  let mut viaB6 := false
  if pf?.isNone then
    pf? ← (try canonEquivB6 lvl keys.size G false catch _ => pure none)  -- §38b: pass 1 = v9
    -- §38a: an open certificate never kernel-checks; drop it
    if let some p := pf? then
      if (← instantiateMVars p).hasFVar then pf? := none
    viaB6 := pf?.isSome
  let some pf := pf? | return (false, false, keys.size, false, false)
  emit (Json.mkObj [("set", "begin"), ("phase", toJson s!"L{lvl} kernel")])
  let proved ← kernelAdd (← freshName "eq") G pf
  emit (Json.mkObj [("set", "begin"), ("phase", toJson s!"L{lvl} reinst")])
  -- (iii) re-instantiation: the atoms put back give `C ↔ R` up to definitional equality (kernel)
  let back := (← instantiateForall G keys).headBeta
  let reinst := match Kernel.isDefEq (← getEnv) {} back (mkIff C R) with
    | .ok b => b
    | .error _ => false
  return (proved, reinst, keys.size, viaB5, viaB6)

/-- §36 pass 2: `pairLevel` on the coarse schema (occurrence-order keys; the δ-form already has `Ne` etc. unfolded). -/
def pairLevel2 (lvl : Nat) (C R nfC nfR : Expr) : MetaM (Bool × Bool × Nat × Bool × Bool) := do
  let (G, keys) ← schema2 lvl #[nfC, nfR] (fun gs => pure (mkIff gs[0]! gs[1]!))
  -- v2 (§14, amended §15): `Iff.rfl`, then skeleton gauge fixing (proof-producing, never touches kept parts), then
  -- the v1 tactics
  let mut pf? ← runTac G (← `(tactic| (intros; exact Iff.rfl)))
  if pf?.isNone then pf? ← (try canonEquiv lvl keys.size G catch _ => pure none)
  if pf?.isNone then pf? ← runTac G (← `(tactic| (intros; first | tauto | aesop | grind)))
  -- §17 B5: last, the canonicaliser with the tie-breaking key
  let mut viaB5 := false
  if pf?.isNone then
    pf? ← (try canonEquiv lvl keys.size G true catch _ => pure none)
    viaB5 := pf?.isSome
  -- §25 B6: last, descent by congruence with a local propositional tactic
  let mut viaB6 := false
  if pf?.isNone then
    pf? ← (try canonEquivB6 lvl keys.size G true catch _ => pure none)
    -- §38a: an open certificate never kernel-checks; drop it
    if let some p := pf? then
      if (← instantiateMVars p).hasFVar then pf? := none
    viaB6 := pf?.isSome
  let some pf := pf? | return (false, false, keys.size, false, false)
  emit (Json.mkObj [("set", "begin"), ("phase", toJson s!"L{lvl} kernel")])
  let proved ← kernelAdd (← freshName "eq") G pf
  emit (Json.mkObj [("set", "begin"), ("phase", toJson s!"L{lvl} reinst")])
  -- (iii) re-instantiation: the atoms put back give `C ↔ R` up to definitional equality (kernel)
  let back := (← instantiateForall G keys).headBeta
  let reinst := match Kernel.isDefEq (← getEnv) {} back (mkIff C R) with
    | .ok b => b
    | .error _ => false
  return (proved, reinst, keys.size, viaB5, viaB6)

/-- The lowest level at which `C` is accepted against reference `R`, with per-level detail. -/
def judgeLevels (C R nfC nfR : Expr) (rl : Array RefLevel) (proj : Name → Bool) :
    MetaM (String × List (String × Json)) := do
  -- level 0 is 𝒢₀ exactly as calibrated (§3, §6a): δ-only canonical forms (no ζ), Meta under the budget, the
  -- kernel on the original pair. The δζ form is for the abstraction at k ≥ 1 only (§11); with ζ, Meta's search on
  -- a swapped equation of `trace_four_conj` exhausted 8 GB (prereg §12).
  -- §32 (v8): level 0 is syntactic equality of the unfolded statements, no evaluation; the kernel confirms on the
  -- original pair
  let some c0 ← canonL0 proj C | return ("canonicalisation failed", [])
  let some r0 ← canonL0 proj R | return ("canonicalisation failed", [])
  if c0 == r0 then
    if (← kernelDefEq C R) == some true then
      return ("level0", [])
  let mut detail : List (String × Json) := []
  let mut undetermined := false
  for lvl in [1, 2] do
    let r := rl[lvl - 1]!
    emit (Json.mkObj [("set", "begin"), ("phase", toJson s!"L{lvl}")])
    -- v2 (§14): disjoint atoms + a contingent R′ ⇒ `C′ ↔ R′` is not valid; reject without search
    if r.countermodel then
      let kc ← atomKeys lvl #[nfC]
      let kr ← atomKeys lvl #[nfR]
      if kc.all (fun k => !kr.any (· == k)) then
        detail := detail ++ [(s!"L{lvl}", Json.mkObj [("disjoint", toJson true), ("countermodel", toJson true)])]
        continue
    let res ← budgeted (pairLevel lvl C R nfC nfR)
    let (eqv, reinst, n, viaB5, viaB6) := res.1.getD (false, false, 0, false, false)
    detail := detail ++ [(s!"L{lvl}", Json.mkObj [("equiv", toJson eqv), ("reinst", toJson reinst),
      ("countermodel", toJson r.countermodel), ("cm_phase", toJson r.phase), ("b5", toJson viaB5), ("b6", toJson viaB6),
      ("atoms", toJson n), ("timeout", toJson res.1.isNone)])]
    if eqv && reinst && r.countermodel then return (s!"level{lvl}", detail)
    if eqv && !r.countermodel then undetermined := true
  return (if undetermined then "undetermined" else "not accepted", detail)

/-- §36 pass 2: acceptance on the coarse schema. `some level` if accepted; the detail either way. -/
def judgeLevels2 (C R nfC2 nfR2 : Expr) (rl : Array RefLevel) :
    MetaM (Option String × List (String × Json)) := do
  let mut detail : List (String × Json) := []
  for lvl in [1, 2] do
    let r := rl[lvl - 1]!
    if r.s2.isNone then continue
    if r.cm2 then
      let kc ← atomKeys2 lvl #[nfC2]
      let kr ← atomKeys2 lvl #[nfR2]
      if kc.all (fun k => !kr.any (· == k)) then
        detail := detail ++ [(s!"P2L{lvl}", Json.mkObj [("disjoint", toJson true)])]
        continue
    let res ← budgeted (pairLevel2 lvl C R nfC2 nfR2)
    let (eqv, reinst, n, _, viaB6) := res.1.getD (false, false, 0, false, false)
    detail := detail ++ [(s!"P2L{lvl}", Json.mkObj [("equiv", toJson eqv), ("reinst", toJson reinst),
      ("countermodel", toJson r.cm2), ("atoms", toJson n), ("b6", toJson viaB6), ("timeout", toJson res.1.isNone)])]
    if eqv && reinst && r.cm2 then return (some s!"level{lvl}", detail)
  return (none, detail)

/-- §36: pass 2, under its own budget, only where pass 1 did not accept (so pass 1's acceptances are v8's). -/
def pass2 (C R : Expr) (st : String) (detail : List (String × Json)) (rl : Array RefLevel) :
    MetaM (String × List (String × Json) × Bool) := do
  -- §38a: also after a pass-1 timeout (pass 2 has its own budget; §36 registers no skip)
  if st == "level0" || st == "level1" || st == "level2" || st == "canonicalisation failed" then
    return (st, detail, false)
  if rl.all (·.s2.isNone) then return (st, detail, false)
  let proj := isProjectDef (← getEnv)
  let r ← budgeted (do
    let some nfC2 ← canon2 proj C | return (none, [])
    let some nfR2 ← canon2 proj R | return (none, [])
    judgeLevels2 C R nfC2 nfR2 rl)
  match r.1 with
  | some (some lv, d) => return (lv, detail ++ d ++ [("pass", toJson 2)], true)
  | some (none, d) => return (st, detail ++ d, false)
  | none => return (st, detail ++ [("P2", toJson "timeout")], false)

/-- §36 verdict step, after the status is fixed (own budgets; it never changes the status): separation on the coarse
schema at L₁ and L₂, refutation of C in the real environment, the verdict, the cause of an undetermined verdict,
and the consistency check. -/
def verdictStep (C R : Expr) (st : String) (rl : Array RefLevel) : MetaM (List (String × Json)) := do
  let lv : Option Nat :=
    if st == "level0" then some 0 else if st == "level1" then some 1 else if st == "level2" then some 2 else none
  let proj := isProjectDef (← getEnv)
  let prods ← producerTable
  let dprods ← dataProducerTable
  let cache ← IO.mkRef (#[] : Array (Name × Expr))
  let pbE : PhaseB := { producers := prods, guarded := true, dataProducers := dprods, lookahead := true,
                        canonCache := some cache, eqAtoms := true }
  let nfC2? ← canon2 proj C
  let nfR2? ← canon2 proj R
  let mut sep : Array Bool := #[false, false]
  -- §38a: a separation direction stopped by its budget, per level
  let mut sepBudget : Array Bool := #[false, false]
  let mut sepErr : Array String := #[]
  -- §36b: separation uses producers and the equality atoms, not the (expensive) lookahead
  let pbS : PhaseB := { producers := prods, guarded := true, eqAtoms := true }
  if let (some nfC2, some nfR2) := (nfC2?, nfR2?) then
    for lvl in [1, 2] do
      -- §36b: the two directions as ordinary countermodel searches (`∀ atoms, C′ → R′`, then `R′ → C′`), each under
      -- its own budget, so that the hypothesis side is proved as a kept binder and the other side's binders are
      -- instantiated; either countermodel gives `¬ ∀ atoms, (C′ ↔ R′)` through `Iff.mp` / `Iff.mpr`
      for dir in [0, 1] do
        if sep[lvl - 1]! then continue
        let r ← budgetedN (budget / 2) (do
          let (G, keys) ← schema2 lvl #[nfC2, nfR2] (fun gs => pure (mkIff gs[0]! gs[1]!))
          let (S1, keys1) ← schema2 lvl #[nfC2, nfR2] (fun gs =>
            if dir == 0 then mkArrow gs[0]! gs[1]! else mkArrow gs[1]! gs[0]!)
          unless keys1 == keys do return false
          let (cm?, _) ← countermodelE lvl keys S1 (some pbS)
          let some cm := cm? | return false
          let pf ← withLocalDeclD `h G fun h => do
            let inner ← forallBoundedTelescope G (some keys.size) fun avs _ => do
              mkLambdaFVars avs (← mkAppM (if dir == 0 then ``Iff.mp else ``Iff.mpr) #[mkAppN h avs])
            mkLambdaFVars #[h] (mkApp cm.cert inner)
          kernelAdd (← freshName "sep") (mkNot G) pf)
        if r.1.getD false then sep := sep.set! (lvl - 1) true
        if r.1.isNone then
          if (r.2.splitOn "heartbeat").length > 1 then sepBudget := sepBudget.set! (lvl - 1) true
          else sepErr := sepErr.push r.2
  let refuted := (← budgetedN (budget / 4) (do
      let (cm?, _) ← countermodelE 0 #[] C (some pbE)
      match cm? with
      | some cm => kernelAdd (← freshName "refC") (mkNot C) cm.cert
      | none => pure false)).1.getD false
  let defect := match lv with
    | some k => refuted || (sep[0]! && k ≤ 1) || (sep[1]! && k ≤ 2)
    | none => false
  let verdict := match lv with
    | some k => s!"level{k}"
    | none => if refuted then "refuted" else if sep[1]! then "separated" else "undetermined"
  let cause : String :=
    if verdict != "undetermined" then ""
    else if st == "timeout" || st == "canonicalisation failed" then "budget"
    else if st == "undetermined" then (if rl.any (·.valid) then "R′ valid" else "no countermodel found")
    else if sep[0]! then (if sepBudget[1]! then "separated at 1; budget at 2" else "separated at 1; open at 2")
    else if sepBudget[0]! || sepBudget[1]! then "budget (separation)"
    else if !sepErr.isEmpty then "error (separation)"
    else "open"
  return [("verdict", toJson verdict), ("cause", toJson cause), ("sep_L1", toJson sep[0]!),
    ("sep_L2", toJson sep[1]!), ("refuted", toJson refuted)] ++
    (if sepErr.isEmpty then [] else [("sep_error", toJson sepErr)]) ++
    (if defect then [("DEFECT", toJson "accepted and separated or refuted")] else [])

/-- One candidate against one reference: canonicalise, then the lowest level, the whole check under one budget. -/
def judgeCore (set refN candN : String) (C R nfR : Expr) (rl : Array RefLevel) :
    MetaM (String × List (String × Json)) := do
  emit (Json.mkObj [("set", "begin"), ("phase", toJson set), ("ref", toJson refN), ("cand", toJson candN)])
  let t0 ← IO.monoMsNow
  let proj := isProjectDef (← getEnv)
  let res ← budgeted do
    let some nfC ← canon proj C | return ("canonicalisation failed", [])
    judgeLevels C R nfC nfR rl proj
  let (st, detail) := res.1.getD ("timeout", [])
  let (st, detail, _) ← pass2 C R st detail rl
  -- §36a: the verdict step on non-accepted, non-X rows (an accepted row's verdict is its level)
  let accepted := st == "level0" || st == "level1" || st == "level2"
  let vd ← if set == "X" then pure [] else if accepted then pure [("verdict", toJson st), ("cause", toJson "")]
    else verdictStep C R st rl
  return (st, [("ms", toJson ((← IO.monoMsNow) - t0))] ++ detail ++ vd)

/-- `judgeCore`, written out as one row. -/
def judge (set refN candN : String) (C R nfR : Expr) (rl : Array RefLevel) : MetaM Unit := do
  let (st, rest) ← judgeCore set refN candN C R nfR rl
  emit (Json.mkObj ([("set", toJson set), ("ref", toJson refN), ("cand", toJson candN), ("status", toJson st)] ++ rest))

end StatementCheck
