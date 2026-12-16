/-
Dump, for every constant of the project (modules under P, Q, R, Statements, Main), its kind,
module, declaration ranges, and the constants its type and its value refer to.
Run:  ALP_OUT=<file> lean Extract.lean   (with the project's LEAN_PATH; prepend the import line).
Output: JSON lines.  {"names":[...]} last; constants refer to names by index.
-/
open Lean Elab Command

namespace AlpExtract

def projRoots : List Name := [`P, `Q, `R, `Statements, `Main]

structure St where
  ids : Std.HashMap Name Nat := {}
  names : Array Name := #[]

abbrev M := StateT St CommandElabM

def idOf (n : Name) : M Nat := do
  match (← get).ids[n]? with
  | some i => pure i
  | none =>
    let i := (← get).names.size
    modify fun s => { ids := s.ids.insert n i, names := s.names.push n }
    pure i

def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => if isClass env ci.name then "class" else if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def rangeJson (r : DeclarationRange) : Json :=
  Json.arr #[r.pos.line, r.pos.column, r.endPos.line, r.endPos.column]

def run : M Unit := do
  let out ← (·.getD "extract.jsonl") <$> (IO.getEnv "ALP_OUT" : IO _)
  let h ← IO.FS.Handle.mk out .write
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? n | continue
    let mod := modNames[mi.toNat]!
    unless projRoots.contains mod.getRoot do continue
    let tyC := ci.type.getUsedConstantsAsSet
    let allC := ci.getUsedConstantsAsSet
    let mut ty := #[]
    for c in tyC.toArray do ty := ty.push (← idOf c)
    let mut val := #[]
    for c in allC.toArray do
      unless tyC.contains c do val := val.push (← idOf c)
    let rg := declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n
    let mut o : Json := Json.mkObj [
      ("i", (← idOf n)), ("m", toString mod), ("k", kindOf env ci),
      ("t", Json.arr (ty.map toJson)), ("v", Json.arr (val.map toJson))]
    if let some r := rg then
      o := o.setObjVal! "r" (rangeJson r.range) |>.setObjVal! "s" (rangeJson r.selectionRange)
    let mut flags := #[]
    if (← liftM (m := CommandElabM) <| liftCoreM <| Meta.isInstance n) then flags := flags.push "inst"
    if isPrivateName n then flags := flags.push "private"
    if isNoncomputable env n then flags := flags.push "noncomputable"
    if (getReducibilityStatusCore env n) == .reducible then flags := flags.push "reducible"
    if (getReducibilityStatusCore env n) == .irreducible then flags := flags.push "irreducible"
    if isProtected env n then flags := flags.push "protected"
    if n.isInternalDetail then flags := flags.push "internal"
    if isAuxRecursor env n || isNoConfusion env n then flags := flags.push "auxrec"
    if ci.isUnsafe then flags := flags.push "unsafe"
    if let .defnInfo _ := ci then
      -- a definition whose type is a proposition? record sort info cheaply: skip
      pure ()
    unless flags.isEmpty do o := o.setObjVal! "f" (toJson flags)
    if let some info := getStructureInfo? env n then
      o := o.setObjVal! "fields" (toJson (info.fieldNames.map toString))
    if let .inductInfo iv := ci then
      o := o.setObjVal! "ctors" (toJson (iv.ctors.map toString))
    if let some p := env.getProjectionFnInfo? n then
      o := o.setObjVal! "proj" (toString p.ctorName)
    h.putStrLn o.compress
    count := count + 1
  -- kind and module of every referenced constant outside the project
  let mut ext := #[]
  let names := (← get).names
  for i in [0:names.size] do
    let n := names[i]!
    let some mi := env.getModuleIdxFor? n | continue
    if projRoots.contains (modNames[mi.toNat]!).getRoot then continue
    let some ci := env.find? n | continue
    ext := ext.push (Json.arr #[i, kindOf env ci, mi.toNat])
  h.putStrLn (Json.mkObj [("ext", Json.arr ext)]).compress
  h.putStrLn (Json.mkObj [("names", toJson (names.map toString))]).compress
  h.putStrLn (Json.mkObj [("modules", toJson (modNames.map toString))]).compress
  h.flush
  IO.println s!"extracted {count} constants, {(← get).names.size} names"

end AlpExtract

#eval show CommandElabM Unit from do discard <| AlpExtract.run.run {}
