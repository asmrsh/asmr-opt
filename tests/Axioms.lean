import AsmrOpt
import Lean.Elab.Command

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let rules := AsmrOpt.Rule.all.map fun rule => Name.str `AsmrOpt rule.theoremName
  let dispatch := [`AsmrOpt.single, `AsmrOpt.pair, `AsmrOpt.triple, `AsmrOpt.stackFrame, `AsmrOpt.privatePushPop,
                   `AsmrOpt.PairRewrite.inContext, `AsmrOpt.PairRewrite.fewer,
                   `AsmrOpt.TripleRewrite.inContext, `AsmrOpt.TripleRewrite.fewer,
                   `AsmrOpt.Symbolic.equivalent_of_signature, `AsmrOpt.Discovery.search,
                   `AsmrOpt.Algorithm.repeatedAddToMultiply, `AsmrOpt.Algorithm.multiplyToRepeatedAdd,
                   `AsmrOpt.Algorithm.multiplyFewerInstructions]
  for decl in rules ++ dispatch do
    unless (← getEnv).contains decl do
      throwError "unknown theorem {decl}"
    let dependencies ← collectAxioms decl
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "{decl} depends on unapproved axiom {dependency}"
    logInfo m!"{decl}: {dependencies}"
