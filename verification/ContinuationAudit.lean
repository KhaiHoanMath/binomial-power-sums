import BinomialPowerSums.CoincidentConvexity
import BinomialPowerSums.CoincidentHarmonic
import BinomialPowerSums.CoincidentMixedTriple
import BinomialPowerSums.CoincidentOrdinaryBlocks
import BinomialPowerSums.CoincidentOrdinaryFirst
import BinomialPowerSums.CoincidentOrdinarySquare
import BinomialPowerSums.CoincidentOrdinaryTriple
import BinomialPowerSums.DivisorialMiddleDegree
import BinomialPowerSums.FifthConifoldField
import BinomialPowerSums.FifthConifoldSeed
import BinomialPowerSums.FifthFrobeniusBlock
import BinomialPowerSums.FifthFrobeniusCoefficients
import BinomialPowerSums.FifthFuchsObstruction
import BinomialPowerSums.FifthIndicial
import BinomialPowerSums.FifthLocalMonodromy
import BinomialPowerSums.FifthLocalOperator
import BinomialPowerSums.FormalLogExtension
import BinomialPowerSums.FrobeniusSimplicity
import BinomialPowerSums.FullPrimeBlocks
import BinomialPowerSums.FullPrimeDirections
import BinomialPowerSums.FullPrimeField
import BinomialPowerSums.FullPrimeJacobian
import BinomialPowerSums.FullPrimeProduct
import BinomialPowerSums.HigherFormalLog
import BinomialPowerSums.HigherFormalLogCube
import BinomialPowerSums.HigherLogConstants
import BinomialPowerSums.HigherRegularSingular
import BinomialPowerSums.LocalBlockTransport
import BinomialPowerSums.QuarticFrobenius
import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.SimpleConstituentSerre
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Kernel recheck of the 13 December continuation

The target modules are the new `BinomialPowerSums/*.lean` files relative
to baseline commit `2609b3b671f56207d83b35703551d579b5e12846`.
Every serialized declaration is examined, including private and generated
entries outside the project namespace. All declared types are kernel-checked;
every available body is independently kernel-checked and its inferred type
is compared with the serialized declared type by kernel definitional equality.
Axioms, unsafe declarations, and partial declarations are rejected in these
modules. Every serialized dependency is checked against the standard axiom
allowlist, including the dependencies of bodies with duplicate names.
The audit also fails if any target module is absent from the imports.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let opts ← getOptions
  let targets := #[
    `BinomialPowerSums.CoincidentConvexity,
    `BinomialPowerSums.CoincidentHarmonic,
    `BinomialPowerSums.CoincidentMixedTriple,
    `BinomialPowerSums.CoincidentOrdinaryBlocks,
    `BinomialPowerSums.CoincidentOrdinaryFirst,
    `BinomialPowerSums.CoincidentOrdinarySquare,
    `BinomialPowerSums.CoincidentOrdinaryTriple,
    `BinomialPowerSums.DivisorialMiddleDegree,
    `BinomialPowerSums.FifthConifoldField,
    `BinomialPowerSums.FifthConifoldSeed,
    `BinomialPowerSums.FifthFrobeniusBlock,
    `BinomialPowerSums.FifthFrobeniusCoefficients,
    `BinomialPowerSums.FifthFuchsObstruction,
    `BinomialPowerSums.FifthIndicial,
    `BinomialPowerSums.FifthLocalMonodromy,
    `BinomialPowerSums.FifthLocalOperator,
    `BinomialPowerSums.FormalLogExtension,
    `BinomialPowerSums.FrobeniusSimplicity,
    `BinomialPowerSums.FullPrimeBlocks,
    `BinomialPowerSums.FullPrimeDirections,
    `BinomialPowerSums.FullPrimeField,
    `BinomialPowerSums.FullPrimeJacobian,
    `BinomialPowerSums.FullPrimeProduct,
    `BinomialPowerSums.HigherFormalLog,
    `BinomialPowerSums.HigherFormalLogCube,
    `BinomialPowerSums.HigherLogConstants,
    `BinomialPowerSums.HigherRegularSingular,
    `BinomialPowerSums.LocalBlockTransport,
    `BinomialPowerSums.QuarticFrobenius,
    `BinomialPowerSums.QuarticMonodromy,
    `BinomialPowerSums.SimpleConstituentSerre]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut names : NameSet := {}
  let mut checked : NameSet := {}
  let mut entries : Nat := 0
  let mut bodies : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if targets.contains mod.module then
      found := found.insert mod.module
      for decl in data.constants do
        if decl.isAxiom || decl.isUnsafe || decl.isPartial then
          throwError "{mod.module}: forbidden declaration {decl.name}"
        match Kernel.check env {} decl.type with
        | .error ex =>
          throwError "{mod.module}: type of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
        | .ok sort =>
          match Kernel.whnf env {} sort with
          | .ok (.sort _) => pure ()
          | .ok _ => throwError "{mod.module}: declared type of {decl.name} is not a type"
          | .error ex =>
            throwError "{mod.module}: sort of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
        if let some body := decl.value? true then
          let inferred ← match Kernel.check env {} body with
            | .ok inferred => pure inferred
            | .error ex =>
              throwError "{mod.module}: body of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
          match Kernel.isDefEq env {} inferred decl.type with
          | .ok true => pure ()
          | .ok false =>
            throwError "{mod.module}: body of {decl.name} does not have its declared type"
          | .error ex =>
            throwError "{mod.module}: type comparison for {decl.name} failed:\n{ex.toMessageData opts}"
          bodies := bodies + 1
        for dep in decl.getUsedConstantsAsSet.insert decl.name do
          unless checked.contains dep do
            match env.checked.get.find? dep with
            | none => throwError "{mod.module}: {decl.name} refers to unavailable declaration {dep}"
            | some info =>
              if info.isUnsafe || info.isPartial then
                throwError "{mod.module}: {decl.name} refers to unsafe or partial declaration {dep}"
            for ax in ← collectAxioms dep do
              unless allowed.contains ax do
                throwError "{mod.module}: {decl.name} depends on {ax} through {dep}"
            checked := checked.insert dep
        names := names.insert decl.name
        entries := entries + 1
  for target in targets do
    unless found.contains target do
      throwError "Required continuation module was not imported: {target}"
  if entries == 0 then throwError "No continuation declarations found"
  logInfo m!"Kernel-checked {entries} serialized declaration types and {bodies} bodies in {found.size} continuation modules ({names.size} distinct names); axiom dependencies are restricted to propext, Classical.choice, Quot.sound."
