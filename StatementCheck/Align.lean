import StatementCheck.Judge

/-! # Aligning a candidate with its reference

Universe names and instance paths can differ between two copies of the same statement. Each change made here is an
injective renaming or is kept only if the kernel confirms it is definitionally equal to the input. -/

open Lean Meta

namespace StatementCheck

/-- The universe parameters of a level, left to right. -/
def levelParamsOf (l : Level) (acc : Array Name) : Array Name :=
  match l with
  | .param n => if acc.contains n then acc else acc.push n
  | .succ l => levelParamsOf l acc
  | .max a b | .imax a b => levelParamsOf b (levelParamsOf a acc)
  | _ => acc

/-- The universe parameters of `e` in pre-order (binder types before bodies, functions before arguments): a fixed
order, unlike `collectLevelParams`'. Shared subterms are visited once. -/
partial def levelOrder (e : Expr) : StateM (Array Name × Std.HashSet Expr) Unit := do
  if (← get).2.contains e then return
  modify fun (ns, vs) => (ns, vs.insert e)
  match e with
  | .sort l => modify fun (ns, vs) => (levelParamsOf l ns, vs)
  | .const _ ls => for l in ls do modify fun (ns, vs) => (levelParamsOf l ns, vs)
  | .app f a => do levelOrder f; levelOrder a
  | .lam _ t b _ | .forallE _ t b _ => do levelOrder t; levelOrder b
  | .letE _ t v b _ => do levelOrder t; levelOrder v; levelOrder b
  | .mdata _ b | .proj _ _ b => levelOrder b
  | _ => pure ()

def levelParamsPre (e : Expr) : Array Name := ((levelOrder e).run (#[], {})).2.1

/-- Every universe level in normal form (`max u v` and `max v u` alike): level equivalence, which the kernel
decides, so it is part of definitional equality. -/
def normLevels (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => match e with
    | .const n ls => return .done (.const n (ls.map Level.normalize))
    | .sort l => return .done (.sort l.normalize)
    | e => return .done e)

/-- The universe-carrying constants of `e` with their normalised levels (`Prod.{u, v}`, `Ring.{u}`), shared subterms
once. -/
partial def constLevels (e : Expr) : StateM (Array (Name × List Level) × Std.HashSet Expr) Unit := do
  if (← get).2.contains e then return
  modify fun (cs, vs) => (cs, vs.insert e)
  match e with
  | .const n ls => unless ls.isEmpty do modify fun (cs, vs) => (cs.push (n, ls.map Level.normalize), vs)
  | .app f a => do constLevels f; constLevels a
  | .lam _ t b _ | .forallE _ t b _ => do constLevels t; constLevels b
  | .letE _ t v b _ => do constLevels t; constLevels v; constLevels b
  | .mdata _ b | .proj _ _ b => constLevels b
  | _ => pure ()

def constLevelsOf (e : Expr) : Array (Name × List Level) := ((constLevels e).run (#[], {})).2.1

/-- Size of the multiset intersection. -/
def overlap (a b : Array (Name × List Level)) : Nat := Id.run do
  let mut rest := b.toList
  let mut n := 0
  for x in a do
    if rest.contains x then
      rest := rest.erase x
      n := n + 1
  return n

/-- Injective assignments of `n` names from `pool`, in lexicographic order of positions (identity first). -/
partial def injections (pool : List Name) (n : Nat) : List (List Name) :=
  if n == 0 then [[]] else
  pool.flatMap fun p => (injections (pool.erase p) (n - 1)).map (p :: ·)

/-- Rename the candidate's universe parameters to the reference's (an injective renaming, so the candidate's
statement is unchanged; any choice is sound). With at most 4 parameters on each side, among all injective renamings
the one under which most universe-carrying constants occur identically in the reference (`Prod.{u, v}` fixes which
binder's universe is which); ties, and more parameters, by order of first occurrence in pre-order. -/
def alignUniverses (C R : Expr) : Expr :=
  let cs := levelParamsPre C
  let rs := levelParamsPre R
  if cs.isEmpty then C else
  let fresh := (List.range cs.size).map fun i => Name.mkSimple s!"uc_{i + 1}"
  let pool := rs.toList ++ fresh
  let byOrder := (List.range cs.size).map fun i => pool[i]!
  let rename (tgt : List Name) := C.instantiateLevelParams cs.toList (tgt.map Level.param)
  if cs.size > 4 || rs.size > 4 then rename byOrder else
  let rc := constLevelsOf R
  let best := (injections pool cs.size).foldl (init := (byOrder, overlap (constLevelsOf (rename byOrder)) rc))
    fun (b, s) t =>
      let s' := overlap (constLevelsOf (rename t)) rc
      if s' > s then (t, s') else (b, s)
  rename best.1

/-- Re-synthesise every instance argument in the scoring environment. A reference elaborated in its own module and a
candidate elaborated under the whole library can reach the same instance by different paths (`NormedField.toNormedCommRing`
vs `CommCStarAlgebra.toNormedCommRing` for `ℂ`); the frozen checker compares atoms syntactically, so the two would be
different atoms. An argument is replaced only by a definitionally equal instance, and the caller keeps the result only
if the kernel confirms it definitionally equal to the input: a 𝒢₀ move, applied to both statements. -/
def normInstances (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    unless e.isApp do return .done e
    let f := e.getAppFn
    let args := e.getAppArgs
    let infos := (← getFunInfoNArgs f args.size).paramInfo
    let mut args' := args
    for i in [0:min infos.size args.size] do
      if infos[i]!.binderInfo.isInstImplicit then
        let a := args[i]!
        let some inst ← (try synthInstance? (← inferType a) catch _ => pure none) | continue
        if inst != a then
          if ← (try isDefEq inst a catch _ => pure false) then args' := args'.set! i inst
    return .done (mkAppN f args'))

/-- `normInstances` then `normLevels` under the budget, kept only if the kernel confirms it.
`(statement, changed, kernel_confirmed)`. -/
def normChecked (e : Expr) : MetaM (Expr × Bool × Bool) := do
  let some n := (← budgeted (do normLevels (← instantiateMVars (← normInstances e)))).1 | return (e, false, false)
  if n == e then return (e, false, true)
  if (← kernelDefEq e n) == some true then return (n, true, true)
  return (e, true, false)

end StatementCheck
