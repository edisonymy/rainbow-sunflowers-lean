import Rainbow.Main
import Lean.Util.CollectAxioms

#print axioms Rainbow.rainbow
#print axioms Rainbow.conjecture51
#print axioms Rainbow.conjecture52

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Rainbow.rainbow, ``Rainbow.conjecture51, ``Rainbow.conjecture52] do
    for ax in ← Lean.collectAxioms thm do
      unless allowed.contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
