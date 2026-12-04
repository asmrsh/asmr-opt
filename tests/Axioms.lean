import AsmrOpt
import Lean.Elab.Command

#print axioms AsmrOpt.dropSelfMov64
#print axioms AsmrOpt.dropDuplicateMov
#print axioms AsmrOpt.dropOverwrittenMov
#print axioms AsmrOpt.dropCopyBack64
#print axioms AsmrOpt.dropDoubleNot64
#print axioms AsmrOpt.dropDoubleBswap64
#print axioms AsmrOpt.single
#print axioms AsmrOpt.pair
#print axioms AsmrOpt.PairRewrite.inContext
#print axioms AsmrOpt.PairRewrite.fewer

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [`AsmrOpt.dropSelfMov64, `AsmrOpt.dropDuplicateMov, `AsmrOpt.dropOverwrittenMov,
               `AsmrOpt.dropCopyBack64, `AsmrOpt.dropDoubleNot64, `AsmrOpt.dropDoubleBswap64,
               `AsmrOpt.single, `AsmrOpt.pair, `AsmrOpt.PairRewrite.inContext,
               `AsmrOpt.PairRewrite.fewer] do
    for dependency in ← collectAxioms decl do
      unless allowed.contains dependency do
        throwError "{decl} depends on unapproved axiom {dependency}"
