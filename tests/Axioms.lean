import AsmrOpt
import Lean.Elab.Command

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let rules := AsmrOpt.Rule.all.map fun rule => Name.str `AsmrOpt rule.theoremName
  let algorithms := AsmrOpt.Algorithm.rewrites.flatMap fun rule => [rule.forward, rule.reverse]
  let dispatch := [`AsmrOpt.single, `AsmrOpt.pair, `AsmrOpt.triple, `AsmrOpt.stackFrame, `AsmrOpt.privatePushPop,
                   `AsmrOpt.PairRewrite.inContext, `AsmrOpt.PairRewrite.fewer,
                   `AsmrOpt.TripleRewrite.inContext, `AsmrOpt.TripleRewrite.fewer,
                   `AsmrOpt.Symbolic.equivalent_of_signature, `AsmrOpt.Discovery.search,
                   `AsmrOpt.Algorithm.rewrites,
                   `AsmrOpt.Algorithm.multiplyFewerInstructions,
                   `AsmrOpt.Base64.scalarToVectorEncode6, `AsmrOpt.Base64.vectorToScalarEncode6,
                   `AsmrOpt.Base64.find]
  for decl in rules ++ algorithms ++ dispatch do
    unless (← getEnv).contains decl do
      throwError "unknown theorem {decl}"
    let dependencies ← collectAxioms decl
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "{decl} depends on unapproved axiom {dependency}"
    logInfo m!"{decl}: {dependencies}"
