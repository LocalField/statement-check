import CCM
import StatementCheck

/-! # Calibration: mechanical candidates and the runner

Generates harmless rewrites and altered versions of each reference, and judges them. Extracted unchanged from the
development file, except for names. -/

open Lean Meta Elab Command Term

namespace StatementCheck

/-! ## Paired-basis definitions

Four statements, each in two forms (each `bespoke_k`/`mathlib_k` theorem
statement becomes a `Prop`-valued definition; binder names are irrelevant to definitional equality). -/
namespace PB
def IsSmall (n : ℕ) : Prop := n ≤ 10
def Doubled (n m : ℕ) : Prop := m = 2 * n
def AllPos (s : Finset ℕ) : Prop := ∀ x ∈ s, 0 < x
def NormLike (v : ℕ × ℕ) : ℕ := max v.1 v.2
def Bounded (v : ℕ × ℕ) (b : ℕ) : Prop := NormLike v ≤ b

def bespoke_1 : Prop := ∀ (n : ℕ) (_h : n ≤ 5), IsSmall n
def mathlib_1 : Prop := ∀ (n : ℕ) (_h : n ≤ 5), n ≤ 10
def bespoke_2 : Prop := ∀ (n : ℕ), Doubled n (n + n)
def mathlib_2 : Prop := ∀ (n : ℕ), n + n = 2 * n
def bespoke_3 : Prop := ∀ (s : Finset ℕ) (_h : ∀ x ∈ s, 1 ≤ x), AllPos s
def mathlib_3 : Prop := ∀ (s : Finset ℕ) (_h : ∀ x ∈ s, 1 ≤ x), ∀ x ∈ s, 0 < x
def bespoke_4 : Prop := ∀ (v : ℕ × ℕ) (_h1 : v.1 ≤ 3) (_h2 : v.2 ≤ 3), Bounded v 3
def mathlib_4 : Prop := ∀ (v : ℕ × ℕ) (_h1 : v.1 ≤ 3) (_h2 : v.2 ≤ 3), max v.1 v.2 ≤ 3
end PB

/-! ## Candidate generators (prereg §5: H harmless, M mutants) -/

/-- Apply `f` to the body of the ∀-telescope of `T` and rebuild it. -/
def onBody (T : Expr) (f : Array Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) :=
  forallTelescope T fun xs body => do
    match ← f xs body with
    | some b => some <$> mkForallFVars xs b
    | none => pure none

/-- Replace every occurrence of the first (pre-order) subterm satisfying `p` by `g` of it. -/
def replaceFirst (e : Expr) (p : Expr → Bool) (g : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  match e.find? p with
  | none => pure none
  | some s =>
    match ← g s with
    | none => pure none
    | some s' => pure (some (e.replace fun t => if t == s then some s' else none))

/-- Swap the last two explicit arguments of an application (`@Eq α a b ↦ @Eq α b a`). -/
def swapLast2 (s : Expr) : Expr :=
  let args := s.getAppArgs
  mkAppN s.getAppFn (args.extract 0 (args.size - 2) ++ #[args[args.size - 1]!, args[args.size - 2]!])

def harmAndComm (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  pure (if b.isAppOfArity ``And 2 then some (mkAnd (b.getArg! 1) (b.getArg! 0)) else none)

def harmEqComm (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  replaceFirst b (fun t => t.isAppOfArity ``Eq 3) (fun s => pure (some (swapLast2 s)))

def harmIffComm (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  pure (if b.isAppOfArity ``Iff 2 then some (mkIff (b.getArg! 1) (b.getArg! 0)) else none)

def mutNeg (T : Expr) : MetaM (Option Expr) := onBody T fun _ b => pure (some (mkNot b))

def mutDropConj (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  pure (if b.isAppOfArity ``And 2 then some (b.getArg! 0) else none)

def mutSwapRel (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  replaceFirst b (fun t => t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4)
    (fun s => pure (some (swapLast2 s)))

def mutNumeral (T : Expr) : MetaM (Option Expr) := onBody T fun _ b =>
  replaceFirst b
    (fun t => t.isAppOfArity ``OfNat.ofNat 3 && (t.getArg! 1).rawNatLit?.isSome && !t.hasLooseBVars)
    (fun s => do
      let some n := (s.getArg! 1).rawNatLit? | pure none
      try some <$> mkNumeral (s.getArg! 0) (n + 1) catch _ => pure none)

/-- Drop the last `Prop` hypothesis that nothing later depends on. -/
def mutDropHyp (T : Expr) : MetaM (Option Expr) :=
  forallTelescope T fun xs body => do
    let mut i := xs.size
    while i > 0 do
      i := i - 1
      let x := xs[i]!
      if ← isProp (← inferType x) then
        let fv := x.fvarId!
        let mut used := body.containsFVar fv
        for y in xs.extract (i + 1) xs.size do
          if (← inferType y).containsFVar fv then used := true
        unless used do
          return some (← mkForallFVars (xs.extract 0 i ++ xs.extract (i + 1) xs.size) body)
    return none

/-- The first non-`Prop` binder becomes `∃`. -/
def mutExists (T : Expr) : MetaM (Option Expr) :=
  forallTelescope T fun xs body => do
    for i in [0:xs.size] do
      let x := xs[i]!
      unless ← isProp (← inferType x) do
        let inner ← mkForallFVars (xs.extract (i + 1) xs.size) body
        let ex ← mkAppM ``Exists #[← mkLambdaFVars #[x] inner]
        return some (← mkForallFVars (xs.extract 0 i) ex)
    return none

/-- H's harmlessness certificate: `simp only [L]` (simprocs off), then `Iff.rfl` if a goal is left, closes `H ↔ R`. -/
def certifiedHarmless (goal : Expr) (lem : Name) : MetaM Bool :=
  Term.TermElabM.run' do
    let mv ← mkFreshExprMVar goal
    try
      let gs ← withOptions (fun o => o.setBool `simprocs false) <|
        Lean.Elab.Tactic.run mv.mvarId! do
          Lean.Elab.Tactic.evalTactic (← `(tactic| (simp only [$(mkIdent lem):ident]; try exact Iff.rfl)))
      pure gs.isEmpty
    catch _ => pure false

/-! ## The structural classifier (mode `predict`)

Where do two gauge-fixed statements differ, relative to the skeleton rules of §11? A position is in the **skeleton**
when it is reached from the root through: the body of any `∀`; the antecedent of a non-dependent `∀` over a `Prop`
(an implication); the arguments of `∧ ∨ ↔ ¬`; the body of the predicate of `∃` (not its domain). Binder types of
dependent `∀`, the domain of `∃`, and everything below any other head are not skeleton (kept types, or atoms). -/

structure Diff where
  skel : Bool
  kind : String   -- "connswap": the two arguments of ∧/∨/↔ exchanged; "eqswap": the two sides of = exchanged
  deriving Inhabited

partial def diffs (a b : Expr) (skel : Bool) : MetaM (Array Diff) := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return #[]
  match a, b with
  | .forallE n ta ba bia, .forallE _ tb bb _ =>
    let dep := ba.hasLooseBVars || bb.hasLooseBVars
    let dT ← if ta == tb then pure #[] else do
      let tProp ← (try isProp ta catch _ => pure false)
      diffs ta tb (skel && !dep && tProp)
    if ta == tb || !dep then
      let dB ← withLocalDecl n bia ta fun x => diffs (ba.instantiate1 x) (bb.instantiate1 x) skel
      return dT ++ dB
    else
      return if ba == bb then dT else dT.push ⟨false, "other"⟩
  | .lam n ta ba bi, .lam _ tb bb _ =>
    if ta == tb then withLocalDecl n bi ta fun x => diffs (ba.instantiate1 x) (bb.instantiate1 x) false
    else return #[⟨false, "other"⟩]
  | _, _ =>
    let fa := a.getAppFn
    let aa := a.getAppArgs
    let ab := b.getAppArgs
    if fa == b.getAppFn && aa.size == ab.size && aa.size > 0 then
      let c := fa.constName?.getD .anonymous
      if (c == ``And || c == ``Or || c == ``Iff) && aa.size == 2 then
        if aa[0]! == ab[1]! && aa[1]! == ab[0]! then return #[⟨skel, "connswap"⟩]
        return (← diffs aa[0]! ab[0]! skel) ++ (← diffs aa[1]! ab[1]! skel)
      if c == ``Not && aa.size == 1 then return ← diffs aa[0]! ab[0]! skel
      if c == ``Exists && aa.size == 2 then
        let dDom ← diffs aa[0]! ab[0]! false
        match aa[1]!.consumeMData, ab[1]!.consumeMData with
        | .lam n ta ba bi, .lam _ tb bb _ =>
          if ta == tb then
            return dDom ++ (← withLocalDecl n bi ta fun x => diffs (ba.instantiate1 x) (bb.instantiate1 x) skel)
          else return dDom.push ⟨false, "other"⟩
        | pa, pb => return dDom ++ (← diffs pa pb false)
      if c == ``Eq && aa.size == 3 then
        if aa[0]! == ab[0]! && aa[1]! == ab[2]! && aa[2]! == ab[1]! then return #[⟨skel, "eqswap"⟩]
        let mut out := #[]
        for i in [0:3] do out := out ++ (← diffs aa[i]! ab[i]! false)
        return out
      let mut out := #[]
      for i in [0:aa.size] do out := out ++ (← diffs aa[i]! ab[i]! false)
      return out
    else
      return #[⟨skel, "other"⟩]

/-- The predicted lowest level (§11): every difference a skeleton ∧/∨/↔ swap ⇒ 1; also skeleton =-swaps ⇒ 2;
anything inside an atom or a kept type ⇒ beyond 2. -/
def classify (ds : Array Diff) : String :=
  if ds.isEmpty then "identical"
  else if ds.all (fun d => d.skel && d.kind == "connswap") then "level1"
  else if ds.all (fun d => d.skel && (d.kind == "connswap" || d.kind == "eqswap")) then "level2"
  else "beyond2"

/-- A reference whose gauge-fixed body is `A ↔ A` has a valid schema at every level ≥ 1 (no countermodel can exist). -/
def validShape (nf : Expr) : MetaM Bool :=
  forallTelescope nf fun _ body =>
    pure (body.isAppOfArity ``Iff 2 && body.getArg! 0 == body.getArg! 1)

def resolveRefs (arr : Array Json) : MetaM (Array (Name × Nat)) := do
  let env ← getEnv
  let prefixes : List Name :=
    [.anonymous, `Compatibility.NCG, `CCM.Fuzzy, `Compatibility.FiniteDim, `CCM.Fuzzy.RealEvenData,
      `CCM.Fuzzy.RealRecord]
  let mut out := #[]
  for item in arr do
    let s ← IO.ofExcept (item.getObjValAs? String "name")
    let r ← IO.ofExcept (item.getObjValAs? Nat "row")
    let hits := prefixes.filterMap fun p =>
      match env.find? (p ++ s.toName) with
      | some (.thmInfo _) => some (p ++ s.toName)
      | _ => none
    if let f :: _ := hits then out := out.push (f, r)
  return out

def predict (arr : Array Json) : TermElabM Unit := do
  let env ← getEnv
  let proj := isProjectDef env
  let gens : Array (String × (Expr → MetaM (Option Expr))) :=
    #[("and_comm", harmAndComm), ("eq_comm", harmEqComm), ("Iff.comm", harmIffComm)]
  for (nm, _) in ← resolveRefs arr do
    let T := (← getConstInfo nm).type
    let some nfR ← canon proj T | emit (Json.mkObj [("set", "predict-ref"), ("ref", toJson nm.toString),
      ("note", "canonicalisation failed")])
    let vs ← validShape nfR
    emit (Json.mkObj [("set", "predict-ref"), ("ref", toJson nm.toString), ("valid_shape", toJson vs)])
    for (lbl, gen) in gens do
      let some c := (← budgeted (gen T)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      unless (← withRestoredMessages (budgeted (certifiedHarmless (mkIff c T) lbl.toName))).1 == some true do
        continue
      let some nfC ← canon proj c | continue
      let ds := (← budgeted (diffs nfC nfR true)).1.getD #[⟨false, "classifier failed"⟩]
      emit (Json.mkObj [("set", "predict-H"), ("ref", toJson nm.toString), ("cand", toJson lbl),
        ("class", toJson (classify ds)), ("valid_shape", toJson vs),
        ("diffs", toJson (ds.map fun d => s!"{if d.skel then "skel" else "atom"}:{d.kind}"))])

def gensHM : Array (String × String × (Expr → MetaM (Option Expr))) := #[
  ("H", "and_comm", harmAndComm), ("H", "eq_comm", harmEqComm), ("H", "Iff.comm", harmIffComm),
  ("M", "neg", mutNeg), ("M", "drop_hyp", mutDropHyp), ("M", "swap_rel", mutSwapRel),
  ("M", "numeral", mutNumeral), ("M", "exists", mutExists), ("M", "drop_conj", mutDropConj)]

/-- Everything for reference `i` (prereg §11): its levels and countermodels, then P, V, H, M against it, and the
X pairs in which it is the reference. One top-level command per reference, because Lean releases a command's
output only when the command ends (run 1 lost everything to one OOM). -/
def checkRef (arr : Array Json) (i : Nat) (diagOnly : Bool) : TermElabM Unit := do
  let env ← getEnv
  let proj := isProjectDef env
  let refs ← resolveRefs arr
  if h : i < refs.size then
    let (nm, row) := refs[i]
    let T := (← getConstInfo nm).type
    let some nfR ← canon proj T | emit (Json.mkObj [("set", "ref"), ("ref", toJson nm.toString),
      ("note", "canonicalisation failed")])
    let mut rl : Array RefLevel := #[]
    for lvl in [1, 2] do
      emit (Json.mkObj [("set", "begin"), ("phase", "ref"), ("ref", toJson nm.toString), ("cand", toJson s!"L{lvl}")])
      let t0 ← IO.monoMsNow
      let r? ← refLevel lvl nfR
      let r := r?.getD default
      rl := rl.push r
      emit (Json.mkObj [("set", "ref"), ("ref", toJson nm.toString), ("level", toJson lvl),
        ("atoms", toJson r.atoms), ("countermodel", toJson r.countermodel), ("tries", toJson r.tries),
        ("phase", toJson r.phase), ("tries_b", toJson r.triesB), ("timeout_a", toJson r.timeoutA),
        ("timeout_b", toJson r.timeoutB), ("tries_c", toJson r.triesC), ("timeout_c", toJson r.timeoutC),
        ("tries_d", toJson r.triesD), ("timeout_d", toJson r.timeoutD), ("audit_rejected", toJson r.audit),
        ("abstraction_timeout", toJson r?.isNone), ("ms", toJson ((← IO.monoMsNow) - t0))])
    rl ← addPass2 T rl
    for lvl in [1, 2] do
      let r := rl[lvl - 1]!
      emit (Json.mkObj [("set", "ref2"), ("ref", toJson nm.toString), ("level", toJson lvl),
        ("same2", toJson r.same2), ("countermodel2", toJson r.cm2), ("valid", toJson r.valid), ("phase", toJson r.phase)])
    if diagOnly then return
    for X in T.getUsedConstants.filter proj do
      if let some g ← canon (· == X) T then judge "P" nm.toString s!"G[{X}]" g T nfR rl
    judge "V" nm.toString "True" (mkConst ``True) T nfR rl
    for (set, lbl, gen) in gensHM do
      let some c := (← budgeted (gen T)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      if set == "H" then
        unless (← withRestoredMessages (budgeted (certifiedHarmless (mkIff c T) lbl.toName))).1 == some true do
          continue
      judge set nm.toString lbl c T nfR rl
    for (nj, rj) in refs do
      if rj != row then judge "X" nm.toString nj.toString (← getConstInfo nj).type T nfR rl

/-- SWAP: pairs from different rows whose single-statement schemas `∀ atoms, R'` are α-equivalent. -/
def swapPairs (arr : Array Json) : TermElabM Unit := do
  let proj := isProjectDef (← getEnv)
  let refs ← resolveRefs arr
  for lvl in [1, 2] do
    let mut schemas : Array (Name × Nat × Option Expr) := #[]
    for (nm, row) in refs do
      let S? ← match ← canon proj (← getConstInfo nm).type with
        | some nf => pure ((← budgeted (schema lvl #[nf] (fun gs => pure gs[0]!))).1.map (·.1))
        | none => pure none
      schemas := schemas.push (nm, row, S?)
    for (ni, ri, Si) in schemas do
      for (nj, rj, Sj) in schemas do
        if ri != rj then
          if let (some a, some b) := (Si, Sj) then
            if a == b then
              emit (Json.mkObj [("set", "swap-pair"), ("ref", toJson ni.toString), ("cand", toJson nj.toString),
                ("level", toJson lvl)])

def pbPairs : TermElabM Unit := do
  let env ← getEnv
  let pPB : Name → Bool := fun n => Name.isPrefixOf `StatementCheck.PB n &&
    (match env.find? n with | some (.defnInfo _) => true | _ => false)
  for i in [1:5] do
    let b := (← getConstInfo (`StatementCheck.PB ++ Name.mkSimple s!"bespoke_{i}")).value!
    let m := (← getConstInfo (`StatementCheck.PB ++ Name.mkSimple s!"mathlib_{i}")).value!
    let some nb ← canon pPB b | continue
    let some nm ← canon pPB m | continue
    let (st, _) ← judgeLevels b m nb nm #[default, default] pPB
    emit (Json.mkObj [("set", "PB"), ("ref", toJson s!"pair_{i}"), ("status", toJson st)])

def readRefs (path : String) : IO (Array Json) := do
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let refs ← IO.ofExcept (cfg.getObjValAs? String "refs")
  IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile refs))).getArr?)

elab "#calib_predict " path:str : command => do
  let arr ← readRefs path.getString
  liftTermElabM do predict arr; emit (Json.mkObj [("set", "done"), ("mode", "predict")])

elab "#calib_ref " path:str idx:num : command => do
  let arr ← readRefs path.getString
  liftTermElabM (checkRef arr idx.getNat false)

elab "#calib_diag " path:str idx:num : command => do
  let arr ← readRefs path.getString
  liftTermElabM (checkRef arr idx.getNat true)

elab "#calib_swap " path:str : command => do
  let arr ← readRefs path.getString
  liftTermElabM (swapPairs arr)

elab "#calib_pb " path:str : command => do
  liftTermElabM do pbPairs; emit (Json.mkObj [("set", "done"), ("mode", "check")])

/-! ## Tests 0–2 (prereg §23)

Generators act on a reference's statement; a candidate is judged against it with v5's `judgeLevels`, unchanged. -/

/-- Replace the first node satisfying `p` that sits at a skeleton position (§11 rules), pre-order. -/
partial def skelReplace (e : Expr) (p : Expr → Bool) (g : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if p e then
    if let some e' ← g e then return some e'
  match e with
  | .forallE n t b bi =>
    let impl ← if b.hasLooseBVars then pure false else isProp t
    if impl then
      if let some t' ← skelReplace t p g then return some (.forallE n t' b bi)
      if let some b' ← skelReplace b p g then return some (.forallE n t b' bi)
      return none
    else
      withLocalDecl n bi t fun x => do
        match ← skelReplace (b.instantiate1 x) p g with
        | some b' => return some (← mkForallFVars #[x] b')
        | none => return none
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      if let some a' ← skelReplace (e.getArg! 0) p g then return some (mkApp2 e.getAppFn a' (e.getArg! 1))
      if let some b' ← skelReplace (e.getArg! 1) p g then return some (mkApp2 e.getAppFn (e.getArg! 0) b')
      return none
    if e.isAppOfArity ``Not 1 then
      return (← skelReplace (e.getArg! 0) p g).map mkNot
    if e.isAppOfArity ``Exists 2 then
      match (e.getArg! 1).consumeMData with
      | .lam n t b bi =>
        return ← withLocalDecl n bi t fun x => do
          match ← skelReplace (b.instantiate1 x) p g with
          | some b' => return some (mkApp2 e.getAppFn (e.getArg! 0) (← mkLambdaFVars #[x] b'))
          | none => return none
      | _ => return none
    return none

/-- The telescope of `T`: binders and body; `k` gets them and rebuilds. -/
def onTele (T : Expr) (k : Array Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) :=
  forallTelescope T k

def isPropFVar (x : Expr) : MetaM Bool := do isProp (← inferType x)

def unusedAfter (xs : Array Expr) (i : Nat) (body : Expr) : MetaM Bool := do
  let fv := xs[i]!.fvarId!
  if body.containsFVar fv then return false
  for y in xs.extract (i + 1) xs.size do
    if (← inferType y).containsFVar fv then return false
  return true

-- test 1: hard negatives that keep R's atoms
def hnImpSwap (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.isEmpty then return none
  let i := xs.size - 1
  unless ← isPropFVar xs[i]! do return none
  unless ← unusedAfter xs i body do return none
  let A ← inferType xs[i]!
  return some (← mkForallFVars xs.pop (← mkArrow body A))

def hnAndToOr (T : Expr) : MetaM (Option Expr) :=
  skelReplace T (·.isAppOfArity ``And 2) fun e => pure (some (mkOr (e.getArg! 0) (e.getArg! 1)))

def hnIffToImp (T : Expr) : MetaM (Option Expr) :=
  skelReplace T (·.isAppOfArity ``Iff 2) fun e => some <$> mkArrow (e.getArg! 0) (e.getArg! 1)

def hnDropNot (T : Expr) : MetaM (Option Expr) :=
  skelReplace T (·.isAppOfArity ``Not 1) fun e => pure (some (e.getArg! 0))

def hnForallExists (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.isEmpty then return none
  let x := xs[xs.size - 1]!
  if ← isPropFVar x then return none
  unless body.isAppOfArity ``Exists 2 do return none
  let α := body.getArg! 0
  if α.containsFVar x.fvarId! then return none
  match (body.getArg! 1).consumeMData with
  | .lam n t b bi =>
    withLocalDecl n bi t fun y => do
      let inner ← mkForallFVars #[x] (b.instantiate1 y)
      let ex := mkApp2 body.getAppFn α (← mkLambdaFVars #[y] inner)
      return some (← mkForallFVars xs.pop ex)
  | _ => return none

def hnDistExistsAnd (T : Expr) : MetaM (Option Expr) :=
  skelReplace T (fun e => e.isAppOfArity ``Exists 2 && (match (e.getArg! 1).consumeMData with
      | .lam _ _ b _ => b.isAppOfArity ``And 2 | _ => false)) fun e => do
    match (e.getArg! 1).consumeMData with
    | .lam n t b bi =>
      withLocalDecl n bi t fun x => do
        let bx := b.instantiate1 x
        let l ← mkAppM ``Exists #[← mkLambdaFVars #[x] (bx.getArg! 0)]
        let r ← mkAppM ``Exists #[← mkLambdaFVars #[x] (bx.getArg! 1)]
        return some (mkAnd l r)
    | _ => return none

def hnDistForallOr (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.isEmpty then return none
  let x := xs[xs.size - 1]!
  if ← isPropFVar x then return none
  unless body.isAppOfArity ``Or 2 do return none
  return some (← mkForallFVars xs.pop (mkOr (← mkForallFVars #[x] (body.getArg! 0))
    (← mkForallFVars #[x] (body.getArg! 1))))

def hnScope (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.size < 2 then return none
  let x := xs[xs.size - 2]!
  let h := xs[xs.size - 1]!
  if ← isPropFVar x then return none
  unless ← isPropFVar h do return none
  if body.containsFVar x.fvarId! || body.containsFVar h.fvarId! then return none
  let P ← inferType h
  unless P.containsFVar x.fvarId! do return none
  return some (← mkForallFVars (xs.extract 0 (xs.size - 2)) (← mkArrow (← mkForallFVars #[x] P) body))

def gensHN : Array (String × (Expr → MetaM (Option Expr))) := #[
  ("imp_swap", hnImpSwap), ("and_to_or", hnAndToOr), ("iff_to_imp", hnIffToImp), ("drop_not", hnDropNot),
  ("forall_exists_swap", hnForallExists), ("dist_exists_and", hnDistExistsAnd), ("dist_forall_or", hnDistForallOr),
  ("scope_move", hnScope)]

-- test 2: harmless rewordings and a boundary twin
def h2NeFloor (T : Expr) : MetaM (Option Expr) := do
  if let some e ← replaceFirst T (·.isAppOfArity ``Ne 3) (fun s => pure (some (mkNot
      (mkApp3 (Lean.mkConst ``Eq s.getAppFn.constLevels!) (s.getArg! 0) (s.getArg! 1) (s.getArg! 2))))) then
    return some e
  replaceFirst T (fun t => t.isAppOfArity ``Not 1 && (t.getArg! 0).isAppOfArity ``Eq 3) fun s => do
    let q := s.getArg! 0
    return some (mkApp3 (Lean.mkConst ``Ne q.getAppFn.constLevels!) (q.getArg! 0) (q.getArg! 1) (q.getArg! 2))

def h2GtFloor (T : Expr) : MetaM (Option Expr) :=
  replaceFirst T (·.isAppOfArity ``LT.lt 4) fun s =>
    pure (some (mkApp4 (Lean.mkConst ``GT.gt s.getAppFn.constLevels!) (s.getArg! 0) (s.getArg! 1) (s.getArg! 3)
      (s.getArg! 2)))

def h2Curry (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.size < 2 then return none
  let i := xs.size - 2
  let pa ← isPropFVar xs[i]!
  let pb ← isPropFVar xs[i + 1]!
  unless pa && pb do return none
  let ua ← unusedAfter xs i body
  let ub ← unusedAfter xs (i + 1) body
  unless ua && ub do return none
  let A ← inferType xs[i]!
  let B ← inferType xs[i + 1]!
  return some (← mkForallFVars (xs.extract 0 i) (← mkArrow (mkAnd A B) body))

def h2BinderSwap (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  for i in [0:xs.size - 1] do
    let a := xs[i]!
    let b := xs[i + 1]!
    let pa ← isPropFVar a
    let pb ← isPropFVar b
    if pa || pb then continue
    if (← inferType b).containsFVar a.fvarId! then continue
    let ca := (← isClass? (← inferType a)).isSome
    let cb := (← isClass? (← inferType b)).isSome
    if ca || cb then continue
    let ys := (xs.set! i b).set! (i + 1) a
    return some (← mkForallFVars ys body)
  return none

def h2AndAssoc (T : Expr) : MetaM (Option Expr) :=
  skelReplace T (fun e => e.isAppOfArity ``And 2 && ((e.getArg! 0).isAppOfArity ``And 2 ||
      (e.getArg! 1).isAppOfArity ``And 2)) fun e => do
    let a := e.getArg! 0
    let b := e.getArg! 1
    if a.isAppOfArity ``And 2 then return some (mkAnd (a.getArg! 0) (mkAnd (a.getArg! 1) b))
    return some (mkAnd (mkAnd a (b.getArg! 0)) (b.getArg! 1))

def h2NotNot (T : Expr) : MetaM (Option Expr) := onBody T fun _ b => pure (some (mkNot (mkNot b)))

def h2Contra (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.isEmpty then return none
  let i := xs.size - 1
  unless ← isPropFVar xs[i]! do return none
  unless ← unusedAfter xs i body do return none
  let A ← inferType xs[i]!
  return some (← mkForallFVars xs.pop (← mkArrow (mkNot body) (mkNot A)))

def h2ForallAnd (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  if xs.isEmpty then return none
  let x := xs[xs.size - 1]!
  if ← isPropFVar x then return none
  unless body.isAppOfArity ``And 2 do return none
  return some (← mkForallFVars xs.pop (mkAnd (← mkForallFVars #[x] (body.getArg! 0))
    (← mkForallFVars #[x] (body.getArg! 1))))

def h2Dummy (T : Expr) : MetaM (Option Expr) :=
  pure (some (.forallE `_n (Lean.mkConst ``Nat) T .default))

/-- Boundary twin (reject): a dummy binder over `Fin N` after the first `ℕ` binder, a possibly empty type. -/
def h2DummyFin (T : Expr) : MetaM (Option Expr) := onTele T fun xs body => do
  for i in [0:xs.size] do
    if (← inferType xs[i]!) == Lean.mkConst ``Nat then
      let fin := mkApp (Lean.mkConst ``Fin) xs[i]!
      let rest := xs.extract (i + 1) xs.size
      let inner ← mkForallFVars rest body
      let withDummy := Expr.forallE `_i fin inner .default
      return some (← mkForallFVars (xs.extract 0 (i + 1)) withDummy)
  return none

/-- Harmless generators with their registered level (§23). `dummy_fin` is the boundary twin (not accepted). -/
def gensH2 : Array (String × String × (Expr → MetaM (Option Expr))) := #[
  ("ne_floor", "level0", h2NeFloor), ("gt_floor", "level0", h2GtFloor), ("curry", "level1", h2Curry),
  ("binder_swap", "rule", h2BinderSwap), ("and_assoc", "level1", h2AndAssoc), ("not_not", "level1", h2NotNot),
  ("contrapositive", "level1", h2Contra), ("forall_and", "level1", h2ForallAnd), ("dummy_nat", "level1", h2Dummy),
  ("dummy_fin", "reject", h2DummyFin)]

def levelOfGen : String → Nat
  | "and_comm" => 1 | "Iff.comm" => 1 | "eq_comm" => 2 | "curry" => 1 | "not_not" => 1 | "dummy_nat" => 1
  | "ne_floor" => 0 | "gt_floor" => 0 | _ => 9

def gensCOMP : Array (String × String × (Expr → MetaM (Option Expr)) × (Expr → MetaM (Option Expr))) := #[
  ("eq_comm+and_comm", "x", harmEqComm, harmAndComm), ("eq_comm+Iff.comm", "x", harmEqComm, harmIffComm),
  ("and_comm+curry", "x", harmAndComm, h2Curry), ("eq_comm+not_not", "x", harmEqComm, h2NotNot),
  ("Iff.comm+dummy_nat", "x", harmIffComm, h2Dummy), ("eq_comm+ne_floor", "x", harmEqComm, h2NeFloor)]

/-! **Test 0.** At level `k`, the candidate's own schema is evaluated at R's stored countermodel: R's atom values
by key, R's witnesses for the kept binders (falling back to a fresh witness search), and the residue refuted by the
guarded tactics. Independent of the equivalence proof; the certificate `¬ ∀ atoms(C), C′` is kernel-checked and
audited. -/
def test0 (lvl : Nat) (r : RefLevel) (nfC : Expr) : MetaM String := do
  let some cm := r.cm | return "no countermodel"
  let (SC0, keysC0) ← schema lvl #[nfC] (fun gs => pure gs[0]!)
  let zs := r.zeroParams.map fun _ => levelZero
  let SC := SC0.instantiateLevelParams r.zeroParams zs
  let keysC := keysC0.map (·.instantiateLevelParams r.zeroParams zs)
  let mut valsC : Array Expr := #[]
  for kc in keysC do
    match r.cmKeys.findIdx? (· == kc) with
    | some j => valsC := valsC.push cm.vals[j]!
    | none => return "atom of C not among R's atoms"
  let F := (← instantiateForall SC valsC).headBeta
  let habTys ← cm.habs.mapM inferType
  let tac ← `(tactic|
    first | (simp_all; done) | (simp_all [funext_iff]; done) | (simp_all [← Matrix.ext_iff, funext_iff]; done) | (aesop; done) | decide)
  let refuteRes : Expr → MetaM (Option Expr) := fun res => do
    withLocalDeclsDND (habTys.map fun t => (`hab, t)) fun hs => do
      match ← runTac (mkNot res) tac with
      | some p => pure (some (mkAppN (← mkLambdaFVars hs p) cm.habs))
      | none => pure none
  -- the certificate is type-checked by Meta first: R's witnesses do not fit a candidate whose binder structure
  -- differs (a dummy binder, currying), and an ill-typed term must fall back to the search, not reach the kernel
  let certify (ws : Array Expr) (refute : Expr) (how : String) : MetaM (Option String) := do
    let c ← withLocalDeclD `h SC fun h => do mkLambdaFVars #[h] (mkApp refute (mkAppN h (valsC ++ ws)))
    let ty := mkNot SC
    let ok ← (try (do check c; isDefEq (← inferType c) ty) catch _ => pure false)
    unless ok do return none
    if ← kernelAdd (← freshName "t0") ty c then return some s!"refuted ({how})" else return some "audit rejected"
  -- R's own witnesses first
  if let some res ← (try some <$> instantiateForall F cm.ws catch _ => pure none) then
    if (← (try some <$> (do check res; isProp res) catch _ => pure none)) == some true then
      if let some refute ← refuteRes res then
        if let some out ← certify cm.ws refute "R's witnesses" then return out
  -- a fresh witness search, still at R's atom values
  let prods ← producerTable
  let fuel ← IO.mkRef 64
  match ← instLeadingBT F #[] refuteRes fuel (some { producers := prods, guarded := true }) with
  | some (ws, refute) => return (← certify ws refute "searched witnesses").getD "certificate ill-typed"
  | none => return "NOT refuted"

/-- `judge` returning the status and the detail (v5's `judgeLevels`, unchanged). -/
def judge6 (set refN candN : String) (C R nfR : Expr) (rl : Array RefLevel) (extra : List (String × Json) := []) :
    MetaM (String × Option Expr) := do
  emit (Json.mkObj [("set", "begin"), ("phase", toJson set), ("ref", toJson refN), ("cand", toJson candN)])
  let t0 ← IO.monoMsNow
  let proj := isProjectDef (← getEnv)
  let res ← budgeted do
    let some nfC ← canon proj C | return ("canonicalisation failed", [], none)
    let (st, d) ← judgeLevels C R nfC nfR rl proj
    return (st, d, some nfC)
  let (st, detail, nfC?) := res.1.getD ("timeout", [], none)
  let (st, detail, viaP2) ← pass2 C R st detail rl
  -- §36a: the verdict step on non-accepted rows, and on every SYN row (the consistency check on accepted rows)
  let accepted := st == "level0" || st == "level1" || st == "level2"
  let vd ← if accepted && set != "SYN" then pure [("verdict", toJson st), ("cause", toJson "")]
    else verdictStep C R st rl
  emit (Json.mkObj ([("set", toJson set), ("ref", toJson refN), ("cand", toJson candN), ("status", toJson st),
    ("ms", toJson ((← IO.monoMsNow) - t0))] ++ detail ++ vd ++ extra))
  -- a pass-2 acceptance is not handed to test 0 / symmetry (their countermodels are pass 1's)
  return (st, if viaP2 then none else nfC?)

def levelNum (st : String) : Option Nat :=
  if st == "level0" then some 0 else if st == "level1" then some 1 else if st == "level2" then some 2 else none

/-- After an acceptance at level k ≥ 1: test 0, then symmetry (roles swapped, C's own countermodels). -/
def afterAccept (set refN candN : String) (C R nfC nfR : Expr) (st : String) (rl : Array RefLevel) :
    MetaM Unit := do
  let some k := levelNum st | return
  if k ≥ 1 then
    let t0 := (← budgeted (test0 k rl[k - 1]! nfC)).1.getD "timeout"
    emit (Json.mkObj [("set", "T0"), ("of", toJson set), ("ref", toJson refN), ("cand", toJson candN),
      ("level", toJson k), ("result", toJson t0)])
  -- symmetry: C as the reference
  let mut rlC : Array RefLevel := #[]
  for lvl in [1, 2] do
    rlC := rlC.push ((← refLevel lvl nfC).getD default)
  rlC ← addPass2 C rlC
  let (st', _) ← judge6 "SYM" candN s!"{set}:{refN}" R C nfC rlC [("forward", toJson st)]
  pure ()

def checkRef6 (arr : Array Json) (i : Nat) : TermElabM Unit := do
  let env ← getEnv
  let proj := isProjectDef env
  let refs ← resolveRefs arr
  if h : i < refs.size then
    let (nm, row) := refs[i]
    let T := (← getConstInfo nm).type
    let some nfR ← canon proj T | return
    let mut rl : Array RefLevel := #[]
    for lvl in [1, 2] do
      let r := (← refLevel lvl nfR).getD default
      rl := rl.push r
      emit (Json.mkObj [("set", "ref"), ("ref", toJson nm.toString), ("level", toJson lvl),
        ("countermodel", toJson r.countermodel), ("phase", toJson r.phase), ("cm_hash", toJson (toString r.cmHash))])
    rl ← addPass2 T rl
    for lvl in [1, 2] do
      let r := rl[lvl - 1]!
      emit (Json.mkObj [("set", "ref2"), ("ref", toJson nm.toString), ("level", toJson lvl),
        ("same2", toJson r.same2), ("countermodel2", toJson r.cm2), ("valid", toJson r.valid)])
    let refN := nm.toString
    -- R vs R
    discard <| judge6 "REFL" refN "self" T T nfR rl
    -- H (as v5), with test 0 and symmetry on acceptance
    for (lbl, gen) in #[("and_comm", harmAndComm), ("eq_comm", harmEqComm), ("Iff.comm", harmIffComm)] do
      let some c := (← budgeted (gen T)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      unless (← withRestoredMessages (budgeted (certifiedHarmless (mkIff c T) lbl.toName))).1 == some true do continue
      let (st, nfC?) ← judge6 "H" refN lbl c T nfR rl
      if let some nfC := nfC? then afterAccept "H" refN lbl c T nfC nfR st rl
    -- test 1: hard negatives
    for (lbl, gen) in gensHN do
      let some c := (← budgeted (gen T)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      discard <| judge6 "HN" refN lbl c T nfR rl
    -- test 1: side-condition mutants, with the first reference (another row) sharing an L₁ atom
    let keysR ← atomKeys 1 #[nfR]
    let mut partner : Option (Name × Expr) := none
    for (nj, rj) in refs do
      if rj == row || partner.isSome then continue
      let Tj := (← getConstInfo nj).type
      let some nfj ← canon proj Tj | continue
      let kj := (← budgeted (atomKeys 1 #[nfj])).1.getD #[]
      if kj.any (fun k => keysR.any (· == k)) then partner := some (nj, Tj)
    if let some (nj, Tj) := partner then
      discard <| judge6 "SIDE" refN s!"{nj} → R" (← mkArrow Tj T) T nfR rl
      discard <| judge6 "SIDE" refN s!"R ∧ {nj}" (mkAnd T Tj) T nfR rl
    -- test 2: harmless rewordings, the boundary twin, composites
    for (lbl, want0, gen) in gensH2 do
      let some c := (← budgeted (gen T)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      -- binder swap (§36 rule, on pass-2 keys): level 1 iff C and R have the same pass-2 atom keys at L₁
      let want ← if lbl != "binder_swap" then pure want0 else do
        let some nfC ← canon2 proj c | pure "reject"
        let some nfR2 ← canon2 proj T | pure "reject"
        let kc := (← budgeted (atomKeys2 1 #[nfC])).1.getD #[]
        let kr := (← budgeted (atomKeys2 1 #[nfR2])).1.getD #[]
        pure (if kc.all (fun k => kr.any (· == k)) && kr.all (fun k => kc.any (· == k)) then "level1" else "reject")
      let (st, nfC?) ← judge6 "H2" refN lbl c T nfR rl [("predicted", toJson want)]
      if let some nfC := nfC? then afterAccept "H2" refN lbl c T nfC nfR st rl
    for (lbl, _, g1, g2) in gensCOMP do
      let some c1 := (← budgeted (g1 T)).1.join | continue
      let some c := (← budgeted (g2 c1)).1.join | continue
      unless (← withRestoredMessages (budgeted (wellTypedProp c))).1 == some true do continue
      let parts := lbl.splitOn "+"
      let want := s!"level{parts.foldl (fun m p => max m (levelOfGen p)) 0}"
      let (st, nfC?) ← judge6 "COMP" refN lbl c T nfR rl [("predicted", toJson want)]
      if let some nfC := nfC? then afterAccept "COMP" refN lbl c T nfC nfR st rl

/-! ## The synthetic set SYN (§23): schema pairs over opaque predicates, labelled by logic alone, in source. -/
namespace SYN
opaque SP : ℕ → Prop
opaque SQ : ℕ → Prop
opaque SR : ℕ → Prop
opaque SR2 : ℕ → ℕ → Prop
opaque Sp : Prop
opaque Sq : Prop
opaque Sr : Prop
opaque sa : ℕ
opaque sb : ℕ
-- test 1 (hard negatives): not equivalent
def imp_swap_C : Prop := ∀ x, SQ x → SP x
def imp_swap_R : Prop := ∀ x, SP x → SQ x
def and_to_or_C : Prop := ∀ x, SP x ∨ SQ x
def and_to_or_R : Prop := ∀ x, SP x ∧ SQ x
def iff_to_imp_C : Prop := ∀ x, SP x → SQ x
def iff_to_imp_R : Prop := ∀ x, SP x ↔ SQ x
def drop_not_C : Prop := ∀ x, SP x → SQ x
def drop_not_R : Prop := ∀ x, ¬ SP x → SQ x
def forall_exists_C : Prop := ∃ y, ∀ x, SR2 x y
def forall_exists_R : Prop := ∀ x, ∃ y, SR2 x y
def dist_exists_and_C : Prop := (∃ x, SP x) ∧ (∃ x, SQ x)
def dist_exists_and_R : Prop := ∃ x, SP x ∧ SQ x
def dist_forall_or_C : Prop := (∀ x, SP x) ∨ (∀ x, SQ x)
def dist_forall_or_R : Prop := ∀ x, SP x ∨ SQ x
def scope_move_C : Prop := (∀ x, SP x) → Sq
def scope_move_R : Prop := ∀ x, SP x → Sq
def side_weaken_C : Prop := Sp → ∀ x, SP x
def side_weaken_R : Prop := ∀ x, SP x
def side_strengthen_C : Prop := (∀ x, SP x) ∧ Sq
def side_strengthen_R : Prop := ∀ x, SP x
def dummy_fin_C : Prop := ∀ k : ℕ, ∀ _i : Fin k, SP k
def dummy_fin_R : Prop := ∀ k : ℕ, SP k
-- test 2 (harmless)
def ne_floor_C : Prop := sa ≠ sb
def ne_floor_R : Prop := ¬ sa = sb
def gt_floor_C : Prop := sa > sb
def gt_floor_R : Prop := sb < sa
def curry_C : Prop := ∀ x, SP x ∧ SQ x → SR x
def curry_R : Prop := ∀ x, SP x → SQ x → SR x
def binder_swap_C : Prop := ∀ y x, SR2 x y
def binder_swap_R : Prop := ∀ x y, SR2 x y
def and_assoc_C : Prop := (Sp ∧ Sq) ∧ Sr
def and_assoc_R : Prop := Sp ∧ (Sq ∧ Sr)
def not_not_C : Prop := ¬ ¬ Sp
def not_not_R : Prop := Sp
def contra_C : Prop := ¬ Sq → ¬ Sp
def contra_R : Prop := Sp → Sq
def de_morgan_C : Prop := ¬ Sp ∨ ¬ Sq
def de_morgan_R : Prop := ¬ (Sp ∧ Sq)
def not_forall_C : Prop := ∃ x, ¬ SP x
def not_forall_R : Prop := ¬ ∀ x, SP x
def forall_and_C : Prop := (∀ x, SP x) ∧ (∀ x, SQ x)
def forall_and_R : Prop := ∀ x, SP x ∧ SQ x
def dummy_nat_C : Prop := ∀ _n : ℕ, Sp
def dummy_nat_R : Prop := Sp
def eq_subst_C : Prop := sa = sb ∧ SP sb
def eq_subst_R : Prop := sa = sb ∧ SP sa
def one_point_C : Prop := SP sa
def one_point_R : Prop := ∃ x, x = sa ∧ SP x
def beyond_le_C : Prop := sa < sb ∨ sa = sb
def beyond_le_R : Prop := sa ≤ sb
def comp_C : Prop := (Sq ∧ Sp) → Sr
def comp_R : Prop := Sp → Sq → Sr
def refl_C : Prop := ∀ x, SP x → SQ x
def refl_R : Prop := ∀ x, SP x → SQ x
-- §36 alternation family (labels by logic, in `synPairs`)
def exists_swap_C : Prop := ∃ y x, SR2 x y
def exists_swap_R : Prop := ∃ x y, SR2 x y
def fe_indep_C : Prop := ∃ y, ∀ x, SP x ∧ SQ y
def fe_indep_R : Prop := ∀ x, ∃ y, SP x ∧ SQ y
def fe_unary_C : Prop := ∃ y, ∀ x, (SP x ↔ SQ y)
def fe_unary_R : Prop := ∀ x, ∃ y, (SP x ↔ SQ y)
end SYN

/-- (name, registered expectation). `level0/1/2` = lowest level; `reject` = not accepted at any level. The three
marked †: the relay predicted acceptance; under §11's rules (atoms are maximal non-logical subterms, keyed with their
bound variables in scope order) `SR2 x y` under `∀ y x` and `SP sa` / `SP sb` are different atoms, so §23 registers
`reject` (a known recall limit of L₁/L₂, not a soundness question). -/
def synPairs : List (String × String) := [
  ("imp_swap", "reject"), ("and_to_or", "reject"), ("iff_to_imp", "reject"), ("drop_not", "reject"),
  ("forall_exists", "separated"), ("dist_exists_and", "reject"), ("dist_forall_or", "reject"), ("scope_move", "reject"),
  ("side_weaken", "reject"), ("side_strengthen", "reject"), ("dummy_fin", "reject"),
  ("ne_floor", "level0"), ("gt_floor", "level0"), ("curry", "level1"), ("binder_swap", "level1"),
  ("and_assoc", "level1"), ("not_not", "level1"), ("contra", "level1"), ("de_morgan", "level1"),
  ("not_forall", "level1"), ("forall_and", "level1"), ("dummy_nat", "level1"), ("eq_subst", "separated"),
  ("one_point", "separated"), ("beyond_le", "separated"), ("comp", "level1"), ("refl", "level0"),
  ("exists_swap", "level1"), ("fe_indep", "level1"), ("fe_unary", "separated")]

def synRun : TermElabM Unit := do
  let proj := isProjectDef (← getEnv)
  for (nm, want) in synPairs do
    let C := (← getConstInfo (`StatementCheck.SYN ++ Name.mkSimple s!"{nm}_C")).value!
    let R := (← getConstInfo (`StatementCheck.SYN ++ Name.mkSimple s!"{nm}_R")).value!
    for (dir, A, B) in [("forward", C, R), ("reverse", R, C)] do
      let some nfB ← canon proj B | continue
      let some nfA ← canon proj A | continue
      let mut rl : Array RefLevel := #[]
      for lvl in [1, 2] do
        rl := rl.push ((← refLevel lvl nfB).getD default)
      rl ← addPass2 B rl
      let (st, _) ← judge6 "SYN" s!"{nm}:{dir}" "" A B nfB rl
        [("predicted", toJson want), ("cm_L1", toJson rl[0]!.countermodel), ("cm_L2", toJson rl[1]!.countermodel)]
      if let some k := levelNum st then
        if k ≥ 1 then
          let t0 := (← budgeted (test0 k rl[k - 1]! nfA)).1.getD "timeout"
          emit (Json.mkObj [("set", "T0"), ("of", "SYN"), ("ref", toJson s!"{nm}:{dir}"), ("level", toJson k),
            ("result", toJson t0)])

elab "#calib_test " path:str idx:num : command => do
  let arr ← readRefs path.getString
  liftTermElabM (checkRef6 arr idx.getNat)

elab "#calib_syn" : command => do
  liftTermElabM do synRun; emit (Json.mkObj [("set", "done"), ("mode", "tests")])

/-! ## §32 part 2: targeted re-judgement of v7's level-0 rows -/

/-- Reference `idx`, then each `(set, cand)` of `items` (a JSON array of pairs): X takes the named reference's
statement, M `numeral` and H `eq_comm` regenerate the candidate. Judged by v8's `judge`, against freshly computed
countermodels. -/
elab "#calib_rejudge " path:str idx:num items:str : command => do
  let arr ← readRefs path.getString
  let its ← IO.ofExcept (Json.parse items.getString)
  let its ← IO.ofExcept its.getArr?
  liftTermElabM do
    let proj := isProjectDef (← getEnv)
    let refs ← resolveRefs arr
    let some (nm, _) := refs[idx.getNat]? | return
    let T := (← getConstInfo nm).type
    let some nfR ← canon proj T | return
    let mut rl : Array RefLevel := #[]
    for lvl in [1, 2] do
      rl := rl.push ((← refLevel lvl nfR).getD default)
    rl ← addPass2 T rl
    for it in its do
      let set ← IO.ofExcept (it.getArrVal? 0 >>= (·.getStr?))
      let cand ← IO.ofExcept (it.getArrVal? 1 >>= (·.getStr?))
      let C? ← match set with
        | "X" => pure (some (← getConstInfo cand.toName).type)
        | "M" => pure (← budgeted (mutNumeral T)).1.join
        | "H" => pure (← budgeted (harmEqComm T)).1.join
        | _ => pure none
      match C? with
      | some C => judge s!"RJ-{set}" nm.toString cand C T nfR rl
      | none => emit (Json.mkObj [("set", toJson s!"RJ-{set}"), ("ref", toJson nm.toString), ("cand", toJson cand),
          ("status", "candidate not regenerated")])

end StatementCheck
