import EpRigidity.All

/-!
# Axiom check of the whole development

For every theorem declared in a module of the package (module name `EpRigidity` or
`EpRigidity.*`), compute the axioms it depends on (`Lean.collectAxioms`, the function behind
`#print axioms`), and report:
* every theorem whose name ends in `_holds`, and the two theorems `F82.time_expansion` and
  `F82.BB_F6_of_F7`, with their axioms (these should be exactly `[propext, Classical.choice,
  Quot.sound]`);
* the number of theorems of the package, and every theorem whose axioms are not among
  `propext`, `Classical.choice`, `Quot.sound`;
* every `axiom` declaration in a module of the package (there should be none).
-/

open Lean Elab Command

private def isPkgModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    m == `EpRigidity || (`EpRigidity).isPrefixOf m
  | none => false

elab "#check_all_axioms" : command => do
  let env ← getEnv
  let std : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut thms0 : Array Name := #[]
  let mut axDecls : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if isPkgModule env n then
      match ci with
      | .thmInfo _ => thms0 := thms0.push n
      | .axiomInfo _ => axDecls := axDecls.push n
      | _ => pure ()
  let thms := thms0.qsort (fun a b => a.toString < b.toString)
  let mut main : Array Name := #[]
  for n in thms do
    if n.toString.endsWith "_holds" || n == `EpRigidity.F82.time_expansion ||
        n == `EpRigidity.F82.BB_F6_of_F7 then
      main := main.push n
  let mut mainNotExact : Nat := 0
  for n in main do
    let axs ← collectAxioms n
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    let exact := axs.size == 3 && std.all (axs.contains ·)
    if !exact then mainNotExact := mainNotExact + 1
    logInfo m!"MAIN {n} : {axs}{if exact then "" else "  <-- NOT EXACTLY THE STANDARD THREE"}"
  let mut bad : Nat := 0
  for n in thms do
    let axs ← collectAxioms n
    if !(axs.all (std.contains ·)) then
      bad := bad + 1
      logInfo m!"NONSTANDARD {n} : {axs}"
  for n in axDecls do
    logInfo m!"AXIOM DECLARATION {n}"
  logInfo m!"SUMMARY: {main.size} main theorems (`*_holds`, `F82.time_expansion`, `F82.BB_F6_of_F7`), {mainNotExact} of them not exactly [propext, Classical.choice, Quot.sound]; {thms.size} theorems in the package, {bad} with axioms outside the standard three; {axDecls.size} axiom declarations in the package"

#check_all_axioms
